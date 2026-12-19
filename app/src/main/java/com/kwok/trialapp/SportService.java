package com.kwok.trialapp;

import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.PendingIntent;
import android.app.Service;
import android.content.Context;
import android.content.Intent;
import android.content.pm.ServiceInfo;
import android.os.Build;
import android.os.IBinder;
import android.os.PowerManager;

/**
 * Foreground service that keeps sport recording alive with the screen
 * locked or the app in the background. The recording engine itself
 * lives in MainActivity; this service holds the process in the
 * foreground (location type), a partial wake lock, and the ongoing
 * notification with pause/finish actions.
 */
public class SportService extends Service {

    public static final String ACTION_START =
            "com.kwok.trialapp.SPORT_START";
    public static final String ACTION_PAUSE =
            "com.kwok.trialapp.SPORT_PAUSE";
    public static final String ACTION_FINISH =
            "com.kwok.trialapp.SPORT_FINISH";
    public static final String EXTRA_TEXT = "text";

    private static final String CHANNEL_ID = "sport_recording";
    private static final int NOTIFICATION_ID = 2001;

    /** Set by MainActivity while it exists; actions route back to it. */
    public interface ActionCallback {
        void onPauseResume();

        void onFinish();
    }

    public static ActionCallback callback;
    private static SportService instance;

    private PowerManager.WakeLock wakeLock;
    private String currentText = "記錄中";
    private boolean paused;

    public static void start(Context context, String text) {
        Intent intent = new Intent(context, SportService.class);
        intent.setAction(ACTION_START);
        intent.putExtra(EXTRA_TEXT, text);
        if (Build.VERSION.SDK_INT >= 26) {
            context.startForegroundService(intent);
        } else {
            context.startService(intent);
        }
    }

    public static void updateText(Context context, String text) {
        updateText(context, text, false);
    }

    public static void updateText(Context context, String text,
                                  boolean paused) {
        if (instance != null) {
            instance.currentText = text;
            instance.paused = paused;
            // Wake lock only while actually recording: release it for
            // the whole pause, reacquire on resume (also re-arms the
            // 6h cap on long recordings via periodic updates).
            if (paused) {
                instance.releaseWakeLock();
            } else {
                instance.acquireWakeLock();
            }
            instance.showNotification();
        }
    }

    public static void stop(Context context) {
        context.stopService(new Intent(context, SportService.class));
    }

    @Override
    public void onCreate() {
        super.onCreate();
        instance = this;
        NotificationManager manager =
                getSystemService(NotificationManager.class);
        if (manager != null
                && manager.getNotificationChannel(CHANNEL_ID) == null) {
            NotificationChannel channel = new NotificationChannel(
                    CHANNEL_ID, "運動記錄",
                    NotificationManager.IMPORTANCE_LOW);
            channel.setDescription("運動記錄進行中");
            manager.createNotificationChannel(channel);
        }
        PowerManager power = getSystemService(PowerManager.class);
        if (power != null) {
            wakeLock = power.newWakeLock(
                    PowerManager.PARTIAL_WAKE_LOCK, "kktools:sport");
            wakeLock.setReferenceCounted(false);
        }
        acquireWakeLock();
    }

    @Override
    public int onStartCommand(Intent intent, int flags, int startId) {
        if (intent == null) {
            // Restarted by the system after process death: the recording
            // engine lived in MainActivity and is gone, so do not linger
            // as a zombie notification holding a wake lock.
            stopSelf();
            return START_NOT_STICKY;
        }
        String action = intent.getAction();
        if (ACTION_PAUSE.equals(action)) {
            if (callback != null) {
                callback.onPauseResume();
            } else {
                stopSelf();
            }
            return START_NOT_STICKY;
        }
        if (ACTION_FINISH.equals(action)) {
            if (callback != null) {
                callback.onFinish();
            } else {
                stopSelf();
            }
            return START_NOT_STICKY;
        }
        paused = false;
        acquireWakeLock();
        if (intent.hasExtra(EXTRA_TEXT)) {
            currentText = intent.getStringExtra(EXTRA_TEXT);
        }
        showNotification();
        return START_NOT_STICKY;
    }

    private void acquireWakeLock() {
        if (wakeLock != null && !wakeLock.isHeld()) {
            wakeLock.acquire(6 * 60 * 60 * 1000L); // 6h backstop
        }
    }

    private void releaseWakeLock() {
        if (wakeLock != null && wakeLock.isHeld()) {
            wakeLock.release();
        }
    }

    private void showNotification() {
        Intent open = new Intent(this, MainActivity.class);
        open.setFlags(Intent.FLAG_ACTIVITY_SINGLE_TOP);
        PendingIntent openIntent = PendingIntent.getActivity(
                this, 0, open,
                PendingIntent.FLAG_UPDATE_CURRENT
                        | PendingIntent.FLAG_IMMUTABLE);
        PendingIntent pauseIntent = PendingIntent.getService(
                this, 1, serviceIntent(ACTION_PAUSE),
                PendingIntent.FLAG_UPDATE_CURRENT
                        | PendingIntent.FLAG_IMMUTABLE);
        PendingIntent finishIntent = PendingIntent.getService(
                this, 2, serviceIntent(ACTION_FINISH),
                PendingIntent.FLAG_UPDATE_CURRENT
                        | PendingIntent.FLAG_IMMUTABLE);
        Notification notification = new Notification.Builder(
                this, CHANNEL_ID)
                .setContentTitle(paused ? "運動記錄已暫停" : "運動記錄進行中")
                .setContentText(currentText)
                .setSmallIcon(android.R.drawable.ic_menu_mylocation)
                .setContentIntent(openIntent)
                .setOngoing(true)
                .setOnlyAlertOnce(true)
                .addAction(new Notification.Action.Builder(
                        null, paused ? "繼續" : "暫停", pauseIntent).build())
                .addAction(new Notification.Action.Builder(
                        null, "完成", finishIntent).build())
                .build();
        if (Build.VERSION.SDK_INT >= 29) {
            startForeground(NOTIFICATION_ID, notification,
                    ServiceInfo.FOREGROUND_SERVICE_TYPE_LOCATION);
        } else {
            startForeground(NOTIFICATION_ID, notification);
        }
    }

    private Intent serviceIntent(String action) {
        Intent intent = new Intent(this, SportService.class);
        intent.setAction(action);
        return intent;
    }

    @Override
    public void onDestroy() {
        if (instance == this) {
            instance = null;
        }
        releaseWakeLock();
        super.onDestroy();
    }

    @Override
    public IBinder onBind(Intent intent) {
        return null;
    }
}
