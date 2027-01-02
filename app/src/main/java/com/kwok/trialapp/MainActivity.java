package com.kwok.trialapp;

import android.Manifest;
import android.app.Activity;
import android.app.ActivityManager;
import android.app.AlertDialog;
import android.bluetooth.BluetoothAdapter;
import android.bluetooth.BluetoothDevice;
import android.bluetooth.BluetoothGatt;
import android.bluetooth.BluetoothGattCallback;
import android.bluetooth.BluetoothGattCharacteristic;
import android.bluetooth.BluetoothGattService;
import android.bluetooth.BluetoothManager;
import android.bluetooth.BluetoothProfile;
import android.content.BroadcastReceiver;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.ContentValues;
import android.content.SharedPreferences;
import android.content.Context;
import android.content.Intent;
import android.content.IntentFilter;
import android.content.pm.ApplicationInfo;
import android.content.pm.PackageInfo;
import android.content.pm.PackageManager;
import android.content.pm.ResolveInfo;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Paint;
import android.graphics.Typeface;
import android.hardware.Sensor;
import android.hardware.SensorEvent;
import android.hardware.SensorEventListener;
import android.hardware.SensorManager;
import android.hardware.camera2.CameraAccessException;
import android.hardware.camera2.CameraCharacteristics;
import android.hardware.camera2.CameraManager;
import android.database.Cursor;
import android.util.Size;
import android.location.GnssStatus;
import android.location.Location;
import android.location.LocationListener;
import android.location.LocationManager;
import android.net.ConnectivityManager;
import android.opengl.EGL14;
import android.opengl.EGLConfig;
import android.opengl.EGLContext;
import android.opengl.EGLDisplay;
import android.opengl.EGLSurface;
import android.opengl.GLES20;
import android.net.Uri;
import android.net.DhcpInfo;
import android.net.LinkAddress;
import android.net.LinkProperties;
import android.net.Network;
import android.net.NetworkCapabilities;
import android.net.NetworkRequest;
import android.net.RouteInfo;
import android.net.wifi.WifiInfo;
import android.net.wifi.WifiManager;
import android.nfc.NdefMessage;
import android.nfc.NdefRecord;
import android.nfc.NfcAdapter;
import android.nfc.Tag;
import android.nfc.tech.IsoDep;
import android.nfc.tech.Ndef;
import android.nfc.tech.NdefFormatable;
import android.nfc.tech.NfcA;
import android.media.AudioAttributes;
import android.media.AudioFormat;
import android.media.AudioTrack;
import android.os.Build;
import android.os.PowerManager;
import android.os.Bundle;
import android.os.BatteryManager;
import android.os.Environment;
import android.os.Handler;
import android.os.Looper;
import android.os.StatFs;
import android.os.SystemClock;
import android.provider.MediaStore;
import android.content.ContentUris;
import android.telephony.SignalStrength;
import android.telephony.TelephonyManager;
import android.view.Display;
import android.widget.ScrollView;
import android.provider.Settings;
import android.text.Editable;
import android.text.InputType;
import android.text.TextWatcher;
import android.util.DisplayMetrics;
import android.util.TypedValue;
import android.view.Gravity;
import android.view.MotionEvent;
import android.view.Surface;
import android.view.ViewGroup;
import android.view.View;
import android.view.WindowManager;
import android.widget.Button;
import android.widget.EditText;
import android.widget.FrameLayout;
import android.widget.LinearLayout;
import android.widget.SeekBar;
import android.widget.Switch;
import android.widget.TextView;
import android.widget.Toast;
import android.webkit.WebResourceRequest;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;

import java.io.BufferedReader;
import java.io.File;
import java.io.IOException;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.lang.reflect.Method;
import java.net.Inet4Address;
import java.net.HttpURLConnection;
import java.net.InetAddress;
import java.net.URL;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Date;
import java.util.TimeZone;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.UUID;
import java.security.MessageDigest;
import java.util.TreeMap;
import java.util.concurrent.ConcurrentHashMap;

import org.json.JSONObject;

public class MainActivity extends Activity {

    private static final int REQ_BLUETOOTH = 1001;
    private static final int REQ_LOCATION = 1002;
    private static final int REQ_MEDIA = 1003;

    // Hidden BluetoothDevice battery broadcast (no public constant).
    private static final String ACTION_BATTERY_LEVEL_CHANGED =
            "android.bluetooth.device.action.BATTERY_LEVEL_CHANGED";
    private static final String EXTRA_BATTERY_LEVEL =
            "android.bluetooth.device.extra.BATTERY_LEVEL";

    // BLE Battery Service / Battery Level characteristic.
    private static final UUID BATTERY_SERVICE =
            UUID.fromString("0000180f-0000-1000-8000-00805f9b34fb");
    private static final UUID BATTERY_LEVEL_CHAR =
            UUID.fromString("00002a19-0000-1000-8000-00805f9b34fb");

    private final Handler mainHandler = new Handler(Looper.getMainLooper());

    private View homeLayout;
    private View bluetoothLayout;
    private View phoneBatteryLayout;
    private TextView phoneBatteryPercent;
    private TextView phoneBatteryStatus;
    private LinearLayout phoneBatteryRows;
    private BroadcastReceiver phoneBatteryReceiver;
    private TextView bluetoothStatus;
    private LinearLayout bluetoothList;
    private final Map<String, BluetoothDevice> knownDevices = new HashMap<>();
    private final Set<String> connectedAddresses = new HashSet<>();
    private final Map<String, Integer> batteryCache = new ConcurrentHashMap<>();
    private final Set<String> gattAttempted = new HashSet<>();
    // Addresses whose cached battery value came from a one-off BLE read.
    // Those values go stale, so a refresh drops them and re-reads instead
    // of showing the first reading forever.
    private final Set<String> bleBatteryAddresses = ConcurrentHashMap.newKeySet();
    // Bumped on every refresh so late profile-proxy callbacks from an
    // earlier refresh cannot re-add devices that have since disconnected.
    private int refreshGeneration = 0;
    private final List<BluetoothGatt> openGatts = new ArrayList<>();
    // One in-flight BLE battery read per device. A refresh (or returning
    // to the app) resets the attempt flags, and without this guard the
    // re-render would open a second GATT connection to a device whose
    // first read is still pending, which some devices answer with a
    // failed read (status 133) instead of a battery level.
    private final Set<String> gattInFlight = new HashSet<>();
    private final Map<BluetoothGatt, String> gattAddresses = new HashMap<>();
    // Devices seen disconnecting. Late battery broadcasts / GATT reads
    // for these are ignored, so a stale value cannot re-enter the cache
    // after disconnect cleared it and then be shown on reconnect.
    private final Set<String> disconnectedAddresses = ConcurrentHashMap.newKeySet();
    private BroadcastReceiver bluetoothReceiver;
    // Which screen is showing. Saved across recreation (rotation,
    // process death) so the user lands back on the same tool instead
    // of being bounced to the home list.
    private static final int SCREEN_HOME = 0;
    private static final int SCREEN_BLUETOOTH = 1;
    private static final int SCREEN_PHONE_BATTERY = 2;
    private static final int SCREEN_WIFI = 3;
    private static final int SCREEN_STORAGE = 4;
    private static final int SCREEN_LEVEL = 5;
    private static final int SCREEN_FLASHLIGHT = 6;
    private static final int SCREEN_DEVICE = 7;
    private static final int SCREEN_SCREEN_TEST = 8;
    private static final int SCREEN_TONE = 9;
    private static final int SCREEN_MAGNET = 10;
    private static final int SCREEN_GPS = 11;
    private static final int SCREEN_SPORT = 12;
    private static final int SCREEN_SPORT_MAP = 13;
    private static final int SCREEN_TAIWAN = 14;
    private static final int SCREEN_NFC = 15;
    private static final int SCREEN_APPS = 16;
    private static final int SCREEN_STORAGE_ANALYSIS = 17;
    private static final int SCREEN_HARDWARE = 18;
    private static final String STATE_SCREEN = "currentScreen";
    private int currentScreen = SCREEN_HOME;

    // Home list: most recently used tool first, plus search filter.
    private EditText toolSearchInput;
    private final List<View> toolCards = new ArrayList<>();
    private final List<Integer> toolCardScreens = new ArrayList<>();

    // Wi-Fi tool
    private View wifiLayout;
    private TextView wifiStatus;
    private LinearLayout wifiRows;
    private Button wifiLocationButton;
    private ConnectivityManager.NetworkCallback wifiCallback;

    // Storage + RAM tool
    private View storageLayout;
    private LinearLayout storageRows;
    private final Runnable storageRefreshRunnable = new Runnable() {
        @Override
        public void run() {
            if (currentScreen == SCREEN_STORAGE) {
                renderStorage();
                mainHandler.postDelayed(this, 3000);
            }
        }
    };

    // Level + compass tool
    private View levelLayout;
    private TextView levelText;
    private TextView compassText;
    private LevelView levelView;
    private CompassView compassView;
    private SensorManager sensorManager;
    private Sensor accelerometerSensor;
    private Sensor rotationVectorSensor;
    private Sensor magneticSensor;
    private boolean sensorsRegistered = false;
    // Low-pass filtered accelerometer values (m/s^2).
    private final float[] gravity = new float[3];
    private boolean gravityReady = false;
    private final float[] magneticValues = new float[3];
    private boolean magneticReady = false;
    private float compassAzimuth = -1f; // degrees 0-360, -1 = no reading yet
    private final SensorEventListener sensorListener = new SensorEventListener() {
        @Override
        public void onSensorChanged(SensorEvent event) {
            if (event.sensor.getType() == Sensor.TYPE_ACCELEROMETER) {
                float alpha = gravityReady ? 0.15f : 1f;
                for (int i = 0; i < 3; i++) {
                    gravity[i] += alpha * (event.values[i] - gravity[i]);
                }
                gravityReady = true;
                renderLevel();
                if (rotationVectorSensor == null) {
                    updateCompassFromAccelMagnetic();
                }
            } else if (event.sensor.getType() == Sensor.TYPE_ROTATION_VECTOR) {
                float[] matrix = new float[9];
                SensorManager.getRotationMatrixFromVector(matrix, event.values);
                updateCompassFromMatrix(matrix);
            } else if (event.sensor.getType() == Sensor.TYPE_MAGNETIC_FIELD) {
                System.arraycopy(event.values, 0, magneticValues, 0, 3);
                magneticReady = true;
                if (rotationVectorSensor == null) {
                    updateCompassFromAccelMagnetic();
                }
            }
        }

        @Override
        public void onAccuracyChanged(Sensor sensor, int accuracy) {
        }
    };

    // Flashlight tool
    private View flashlightLayout;
    private TextView flashlightStatus;
    private Button flashlightToggleButton;
    private Button flashlightSosButton;
    private TextView flashlightBrightnessLabel;
    private SeekBar flashlightBrightnessSeek;
    private CameraManager cameraManager;
    private String torchCameraId;
    // Torch brightness levels (Android 13+ multi-level torch). Max 1
    // means the device only has on/off, so no brightness control.
    private int torchMaxLevel = 1;
    private int torchLevel = 1;
    private boolean torchOn = false;
    private boolean torchUnavailable = false;
    private boolean torchCallbackRegistered = false;
    private boolean sosRunning = false;
    private int sosStep = 0;
    // SOS timing: on/off durations in ms, … --- … then a pause, repeat.
    private static final long[] SOS_PATTERN = {
            200, 200, 200, 200, 200, 600,   // S: dot dot dot
            600, 200, 600, 200, 600, 600,   // O: dash dash dash
            200, 200, 200, 200, 200, 1400   // S, then pause before repeat
    };
    private final Runnable sosRunnable = new Runnable() {
        @Override
        public void run() {
            if (!sosRunning) {
                return;
            }
            boolean turnOn = sosStep % 2 == 0;
            setTorch(turnOn, false);
            long delay = SOS_PATTERN[sosStep];
            sosStep = (sosStep + 1) % SOS_PATTERN.length;
            mainHandler.postDelayed(this, delay);
        }
    };
    private final CameraManager.TorchCallback torchCallback =
            new CameraManager.TorchCallback() {
                @Override
                public void onTorchModeUnavailable(String cameraId) {
                    if (cameraId.equals(torchCameraId)) {
                        torchUnavailable = true;
                        torchOn = false;
                        if (currentScreen == SCREEN_FLASHLIGHT) {
                            renderFlashlight();
                        }
                    }
                }

                @Override
                public void onTorchModeChanged(String cameraId, boolean enabled) {
                    if (cameraId.equals(torchCameraId)) {
                        torchUnavailable = false;
                        torchOn = enabled;
                        if (currentScreen == SCREEN_FLASHLIGHT) {
                            renderFlashlight();
                        }
                    }
                }
            };

    // Device + sensors tool
    private View deviceLayout;
    private LinearLayout deviceRows;
    private LinearLayout sensorRows;
    private final Map<Sensor, TextView> sensorValueViews = new HashMap<>();
    private final Map<Sensor, Long> sensorLastUpdate = new HashMap<>();
    private boolean allSensorsRegistered = false;
    private final SensorEventListener allSensorListener = new SensorEventListener() {
        @Override
        public void onSensorChanged(SensorEvent event) {
            if (currentScreen != SCREEN_DEVICE) {
                return;
            }
            long now = SystemClock.uptimeMillis();
            Long last = sensorLastUpdate.get(event.sensor);
            if (last != null && now - last < 250) {
                return; // throttle UI updates per sensor
            }
            sensorLastUpdate.put(event.sensor, now);
            TextView view = sensorValueViews.get(event.sensor);
            if (view != null) {
                view.setText(sensorLabel(event.sensor) + "\n"
                        + formatSensorValues(event.values));
            }
        }

        @Override
        public void onAccuracyChanged(Sensor sensor, int accuracy) {
        }
    };

    // Screen test tool
    private View screenTestLayout;
    private TextView touchTestText;
    private View colorTestOverlay;
    private int colorTestIndex = 0;
    private static final int[] COLOR_TEST_COLORS = {
            Color.RED, Color.GREEN, Color.BLUE, Color.WHITE, Color.BLACK};
    private static final String[] COLOR_TEST_NAMES = {"紅", "綠", "藍", "白", "黑"};

    // Tone generator tool
    private View toneLayout;
    private TextView toneFreqText;
    private SeekBar toneFreqSeek;
    private Button toneToggleButton;
    private volatile boolean tonePlaying = false;
    private volatile double toneFrequency = 440.0;
    private Thread toneThread;
    // Bumped on every start/stop so a dying generator thread can
    // never switch off (or overlap) a newer playback.
    private volatile int toneGeneration = 0;

    // GPS tool
    private View gpsLayout;
    private TextView gpsStatus;
    private TextView gpsSpeedValue;
    private LinearLayout gpsRows;
    private Button gpsPermissionButton;
    private Button gpsCopyButton;
    private Button gpsMapsButton;
    private LocationManager locationManager;
    private Location lastLocation;
    private Location prevLocationForSpeed;
    private double gpsMaxSpeedKmh = 0;
    private boolean gpsListening = false;
    private int gnssUsed = -1;
    private int gnssTotal = -1;
    private final LocationListener gpsListener = new LocationListener() {
        @Override
        public void onLocationChanged(Location location) {
            // Prefer GPS fixes; a network fix only fills in until GPS
            // locks, and never overwrites a fresher GPS position.
            if (lastLocation != null
                    && LocationManager.GPS_PROVIDER.equals(lastLocation.getProvider())
                    && !LocationManager.GPS_PROVIDER.equals(location.getProvider())
                    && location.getTime() - lastLocation.getTime() < 30000) {
                return;
            }
            lastLocation = location;
            if (currentScreen == SCREEN_GPS) {
                renderGps();
            }
        }

        @Override
        public void onProviderEnabled(String provider) {
            if (currentScreen == SCREEN_GPS) {
                startGps();
            }
        }

        @Override
        public void onProviderDisabled(String provider) {
            if (currentScreen == SCREEN_GPS) {
                renderGps();
            }
        }

        @Override
        public void onStatusChanged(String provider, int status,
                Bundle extras) {
        }
    };
    private final GnssStatus.Callback gnssCallback =
            new GnssStatus.Callback() {
                @Override
                public void onSatelliteStatusChanged(GnssStatus status) {
                    int used = 0;
                    for (int i = 0; i < status.getSatelliteCount(); i++) {
                        if (status.usedInFix(i)) {
                            used++;
                        }
                    }
                    gnssTotal = status.getSatelliteCount();
                    gnssUsed = used;
                    if (currentScreen == SCREEN_GPS && lastLocation != null) {
                        renderGps();
                    }
                }
            };

    // Sport record tool
    private View sportLayout;
    private TextView sportStatus;
    private TextView sportDistance;
    private LinearLayout sportRows;
    private Button sportStartButton;
    private Button sportFinishButton;
    private Button sportExportGpxButton;
    private Button sportExportCsvButton;
    private Button sportExportAllGpxButton;
    private Button sportExportAllCsvButton;
    private LinearLayout sportHistoryRows;
    private Switch sportBackupSwitch;
    private View sportMapLayout;

    // Taiwan travel tool
    private View taiwanLayout;
    private LinearLayout taiwanContainer;
    private boolean taiwanBuilt;
    private TextView twRateLabel;
    private EditText twHkdInput;
    private EditText twTwdInput;
    private EditText twManualRateInput;
    private TextView twWeatherText;
    private double twRate;
    private long twRateTimeMs;
    private boolean twRateManual;
    private boolean twSyncing;
    private boolean twRateFetching;
    private int twWeatherRequestSeq;
    private String twCityName = "台北";
    private double twCityLat = 25.0330;
    private double twCityLon = 121.5654;

    // NFC reader tool. Reader mode is only on while the page is
    // open and the activity resumed, so scans land here instead of
    // triggering other apps. Last result stays on the page.
    private View nfcLayout;
    private TextView nfcStatus;
    private LinearLayout nfcRows;
    private Button nfcCopyUidButton;
    private Button nfcSettingsButton;
    private NfcAdapter nfcAdapter;
    private boolean nfcReaderActive;
    private String lastNfcUid;
    // True while the status line shows an off/error message, so
    // re-arming the reader replaces it instead of leaving it stale
    // (the last-scan message is otherwise kept across resumes).
    private boolean nfcStatusNeedsReset;
    private BroadcastReceiver nfcStateReceiver;
    private boolean nfcStateReceiverRegistered;

    // Apps / storage analysis / hardware detail tools (v1.32).
    // Lists load on background threads; a generation counter makes
    // late results from an earlier load harmless.
    private View appsLayout;
    private LinearLayout appsContainer;
    private boolean appsBuilt;
    private TextView appsStatus;
    private EditText appsSearchInput;
    private Button appsSortButton;
    private Button appsFilterButton;
    private LinearLayout appsRows;
    private final List<AppEntry> appEntries = new ArrayList<>();
    private boolean appsSortBySize;
    private int appsFilter; // 0 all, 1 user, 2 system
    private int appsLoadGeneration;
    private boolean appsLoading;

    private View storageAnalysisLayout;
    private LinearLayout storageAnalysisContainer;
    private boolean storageAnalysisBuilt;
    private TextView saStatus;
    private Button saPermissionButton;
    private Button saDupButton;
    private Button saDupCancelButton;
    private TextView saDupStatus;
    private LinearLayout saRows;
    private LinearLayout saDupRows;
    private final List<MediaEntry> mediaEntries = new ArrayList<>();
    private int saLoadGeneration;
    private boolean saLoading;
    // Last successful storage scan, for the onResume staleness
    // check: returning from viewing a file must not rescan
    // everything (and wipe duplicate-scan results) every time.
    private boolean saHasLoaded;
    private long saLastLoadMs;
    // 0 = no media permission, 1 = Android 14+ selected
    // photos/videos only, 2 = full media permission.
    private int saLastPermissionState;
    private volatile boolean dupScanCancelled;
    private boolean dupScanning;

    private View hardwareLayout;
    private LinearLayout hardwareContainer;
    private TextView hardwareGpuRow;
    private String hardwareGpuText; // cached after first EGL probe

    private static class AppEntry {
        String label;
        String packageName;
        String versionName;
        long apkBytes;
        boolean system;
        boolean hasLauncher;
    }

    private static class MediaEntry {
        long id;
        String name;
        long size;
        String mime;
        long modifiedSec;
        int mediaType;
    }
    private TextView sportMapInfo;
    private FrameLayout sportMapContainer;
    private WebView sportMapWebView;
    private static final int SPORT_IDLE = 0;
    private static final int SPORT_RECORDING = 1;
    private static final int SPORT_PAUSED = 2;
    private static final int SPORT_FINISHED = 3;
    private int sportState = SPORT_IDLE;
    private final List<Location> sportPoints = new ArrayList<>();
    private final List<Double> sportPointDistances = new ArrayList<>();
    private final List<Integer> sportPointSegments = new ArrayList<>();
    private final List<Double> sportPointAltitudes = new ArrayList<>();
    private final List<Double> sportPointSmoothedAltitudes =
            new ArrayList<>();
    private double sportTotalMeters = 0;
    private long sportElapsedBaseMs = 0;
    private long sportSegmentStartMs = 0;
    private double sportSmoothedAltitude = Double.NaN;
    private double sportAscentMeters = 0;
    private double sportDescentMeters = 0;
    private double sportLastAltitudeForGain = Double.NaN;
    private int sportSegmentId = 1;
    private boolean sportNeedSegmentBreak = false;
    private Boolean sportAltitudeUseMsl = null;
    private boolean sportExported = false;
    private long sportSessionStartWallMs = 0;
    private long sportArchivedId = 0;
    private boolean sportPendingStart = false;
    private boolean sportPendingResume = false;
    private String sportStatusOverride = null;
    private long sportLastNotificationMs = 0;
    private long sportLastPersistMs = 0;
    private SportService.ActionCallback sportCallback;
    private final Runnable sportTickRunnable = new Runnable() {
        @Override
        public void run() {
            if (sportState == SPORT_RECORDING) {
                renderSport();
                mainHandler.postDelayed(this, 1000);
            }
        }
    };
    private final LocationListener sportListener = new LocationListener() {
        @Override
        public void onLocationChanged(Location location) {
            if (sportState == SPORT_RECORDING) {
                addSportPoint(location);
            }
        }

        @Override
        public void onProviderEnabled(String provider) {
            if (LocationManager.GPS_PROVIDER.equals(provider)
                    && sportState == SPORT_RECORDING
                    && sportStatusOverride != null
                    && sportStatusOverride.startsWith("GPS")) {
                sportStatusOverride = null;
                if (currentScreen == SCREEN_SPORT) {
                    renderSport();
                }
            }
        }

        @Override
        public void onProviderDisabled(String provider) {
            if (LocationManager.GPS_PROVIDER.equals(provider)
                    && sportState == SPORT_RECORDING) {
                sportStatusOverride = "GPS 熄咗，記錄暫停更新，開返定位會自動繼續。";
                if (currentScreen == SCREEN_SPORT) {
                    renderSport();
                }
            }
        }

        @Override
        public void onStatusChanged(String provider, int status,
                Bundle extras) {
        }
    };

    // Magnetometer tool
    private View magnetLayout;
    private TextView magnetValue;
    private TextView magnetStrength;
    private TextView magnetAxes;
    private boolean magnetRegistered = false;
    private final SensorEventListener magnetListener = new SensorEventListener() {
        @Override
        public void onSensorChanged(SensorEvent event) {
            if (currentScreen != SCREEN_MAGNET || event.values.length < 3) {
                return;
            }
            float x = event.values[0];
            float y = event.values[1];
            float z = event.values[2];
            double total = Math.sqrt(x * x + y * y + z * z);
            magnetValue.setText(String.format(Locale.US, "%.1f µT", total));
            magnetAxes.setText(String.format(Locale.US,
                    "X %.1f   Y %.1f   Z %.1f µT", x, y, z));
            String label;
            if (total < 30) {
                label = "弱（低過一般地球磁場）";
            } else if (total < 70) {
                label = "正常（地球磁場範圍）";
            } else if (total < 150) {
                label = "強（附近可能有磁性物件）";
            } else {
                label = "好強（貼近磁石或者金屬）";
            }
            int blocks = (int) Math.min(20, total / 10);
            StringBuilder bar = new StringBuilder();
            for (int i = 0; i < 20; i++) {
                bar.append(i < blocks ? '▓' : '░');
            }
            magnetStrength.setText(bar + "\n" + label);
        }

        @Override
        public void onAccuracyChanged(Sensor sensor, int accuracy) {
        }
    };

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        setContentView(R.layout.activity_main);

        homeLayout = findViewById(R.id.homeLayout);
        bluetoothLayout = findViewById(R.id.bluetoothLayout);
        phoneBatteryLayout = findViewById(R.id.phoneBatteryLayout);
        wifiLayout = findViewById(R.id.wifiLayout);
        storageLayout = findViewById(R.id.storageLayout);
        levelLayout = findViewById(R.id.levelLayout);
        flashlightLayout = findViewById(R.id.flashlightLayout);
        deviceLayout = findViewById(R.id.deviceLayout);
        screenTestLayout = findViewById(R.id.screenTestLayout);
        toneLayout = findViewById(R.id.toneLayout);
        magnetLayout = findViewById(R.id.magnetLayout);
        gpsLayout = findViewById(R.id.gpsLayout);
        sportLayout = findViewById(R.id.sportLayout);
        sportMapLayout = findViewById(R.id.sportMapLayout);
        sportMapInfo = findViewById(R.id.sportMapInfo);
        sportMapContainer = findViewById(R.id.sportMapContainer);
        taiwanLayout = findViewById(R.id.taiwanLayout);
        taiwanContainer = findViewById(R.id.taiwanContainer);
        nfcLayout = findViewById(R.id.nfcLayout);
        appsLayout = findViewById(R.id.appsLayout);
        appsContainer = findViewById(R.id.appsContainer);
        storageAnalysisLayout = findViewById(R.id.storageAnalysisLayout);
        storageAnalysisContainer =
                findViewById(R.id.storageAnalysisContainer);
        hardwareLayout = findViewById(R.id.hardwareLayout);
        hardwareContainer = findViewById(R.id.hardwareContainer);
        findViewById(R.id.bluetoothToolCard).setOnClickListener(v -> showBluetoothTool());
        findViewById(R.id.phoneBatteryToolCard).setOnClickListener(v -> showPhoneBatteryTool());
        findViewById(R.id.wifiToolCard).setOnClickListener(v -> showWifiTool());
        findViewById(R.id.storageToolCard).setOnClickListener(v -> showStorageTool());
        findViewById(R.id.levelToolCard).setOnClickListener(v -> showLevelTool());
        findViewById(R.id.flashlightToolCard).setOnClickListener(v -> showFlashlightTool());
        findViewById(R.id.deviceToolCard).setOnClickListener(v -> showDeviceTool());
        findViewById(R.id.screenTestToolCard).setOnClickListener(v -> showScreenTestTool());
        findViewById(R.id.toneToolCard).setOnClickListener(v -> showToneTool());
        findViewById(R.id.magnetToolCard).setOnClickListener(v -> showMagnetTool());
        findViewById(R.id.gpsToolCard).setOnClickListener(v -> showGpsTool());
        findViewById(R.id.sportToolCard).setOnClickListener(v -> showSportTool());
        findViewById(R.id.taiwanToolCard).setOnClickListener(v -> showTaiwanTool());
        findViewById(R.id.nfcToolCard).setOnClickListener(v -> showNfcTool());
        findViewById(R.id.appsToolCard).setOnClickListener(v -> showAppsTool());
        findViewById(R.id.storageAnalysisToolCard)
                .setOnClickListener(v -> showStorageAnalysisTool());
        findViewById(R.id.hardwareToolCard)
                .setOnClickListener(v -> showHardwareTool());
        findViewById(R.id.backButton).setOnClickListener(v -> showHome());
        findViewById(R.id.phoneBatteryBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.wifiBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.storageBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.levelBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.flashlightBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.deviceBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.screenTestBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.toneBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.magnetBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.gpsBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.sportBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.taiwanBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.nfcBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.appsBackButton).setOnClickListener(v -> showHome());
        findViewById(R.id.storageAnalysisBackButton)
                .setOnClickListener(v -> showHome());
        findViewById(R.id.hardwareBackButton)
                .setOnClickListener(v -> showHome());
        findViewById(R.id.sportMapBackButton).setOnClickListener(
                v -> showSportTool());

        wifiStatus = findViewById(R.id.wifiStatus);
        wifiRows = findViewById(R.id.wifiRows);
        wifiLocationButton = findViewById(R.id.wifiLocationButton);
        // Request COARSE together with FINE: on some Android 12 releases
        // (targetSdk 34) a FINE-only request can be silently ignored.
        wifiLocationButton.setOnClickListener(v -> requestPermissions(
                new String[]{Manifest.permission.ACCESS_FINE_LOCATION,
                        Manifest.permission.ACCESS_COARSE_LOCATION}, REQ_LOCATION));
        findViewById(R.id.wifiRefreshButton).setOnClickListener(v -> renderWifi());

        storageRows = findViewById(R.id.storageRows);
        findViewById(R.id.storageRefreshButton).setOnClickListener(v -> renderStorage());

        levelText = findViewById(R.id.levelText);
        compassText = findViewById(R.id.compassText);
        levelView = new LevelView(this);
        compassView = new CompassView(this);
        int dialSize = dp(240);
        LinearLayout.LayoutParams dialParams =
                new LinearLayout.LayoutParams(dialSize, dialSize);
        ((LinearLayout) findViewById(R.id.levelViewContainer))
                .addView(levelView, dialParams);
        ((LinearLayout) findViewById(R.id.compassViewContainer))
                .addView(compassView, dialParams);
        sensorManager = getSystemService(SensorManager.class);
        if (sensorManager != null) {
            accelerometerSensor =
                    sensorManager.getDefaultSensor(Sensor.TYPE_ACCELEROMETER);
            rotationVectorSensor =
                    sensorManager.getDefaultSensor(Sensor.TYPE_ROTATION_VECTOR);
            magneticSensor =
                    sensorManager.getDefaultSensor(Sensor.TYPE_MAGNETIC_FIELD);
        }

        flashlightStatus = findViewById(R.id.flashlightStatus);
        flashlightToggleButton = findViewById(R.id.flashlightToggleButton);
        flashlightSosButton = findViewById(R.id.flashlightSosButton);
        flashlightBrightnessLabel =
                findViewById(R.id.flashlightBrightnessLabel);
        flashlightBrightnessSeek =
                findViewById(R.id.flashlightBrightnessSeek);
        cameraManager = getSystemService(CameraManager.class);
        torchCameraId = findTorchCameraId();
        initTorchBrightness();
        flashlightToggleButton.setOnClickListener(v -> {
            // During SOS the button reads 「開燈」, so a tap must always
            // stop SOS and leave the lamp on, whatever the blink phase.
            boolean wasSos = sosRunning;
            stopSos();
            setTorch(wasSos ? true : !torchOn, true);
        });
        flashlightSosButton.setOnClickListener(v -> {
            if (sosRunning) {
                stopSos();
                setTorch(false, true);
            } else {
                startSos();
            }
        });

        phoneBatteryPercent = findViewById(R.id.phoneBatteryPercent);
        phoneBatteryStatus = findViewById(R.id.phoneBatteryStatus);
        phoneBatteryRows = findViewById(R.id.phoneBatteryRows);
        findViewById(R.id.phoneBatteryRefreshButton)
                .setOnClickListener(v -> refreshPhoneBattery());

        bluetoothStatus = findViewById(R.id.bluetoothStatus);
        bluetoothList = findViewById(R.id.bluetoothList);
        Button bluetoothRefreshButton = findViewById(R.id.bluetoothRefreshButton);
        bluetoothRefreshButton.setOnClickListener(v -> {
            resetBleBatteryAttempts();
            refreshBluetooth(true);
        });

        deviceRows = findViewById(R.id.deviceRows);
        sensorRows = findViewById(R.id.sensorRows);

        touchTestText = findViewById(R.id.touchTestText);
        TouchTestView touchTestView = new TouchTestView(this);
        ((LinearLayout) findViewById(R.id.touchTestContainer)).addView(touchTestView,
                new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT, dp(340)));
        findViewById(R.id.colorTestStartButton)
                .setOnClickListener(v -> startColorTest(0));
        findViewById(R.id.colorRedButton).setOnClickListener(v -> startColorTest(0));
        findViewById(R.id.colorGreenButton).setOnClickListener(v -> startColorTest(1));
        findViewById(R.id.colorBlueButton).setOnClickListener(v -> startColorTest(2));
        findViewById(R.id.colorWhiteButton).setOnClickListener(v -> startColorTest(3));
        findViewById(R.id.colorBlackButton).setOnClickListener(v -> startColorTest(4));

        toneFreqText = findViewById(R.id.toneFreqText);
        toneFreqSeek = findViewById(R.id.toneFreqSeek);
        toneToggleButton = findViewById(R.id.toneToggleButton);
        toneFreqSeek.setProgress(progressForFrequency(toneFrequency));
        toneFreqSeek.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override
            public void onProgressChanged(SeekBar seekBar, int progress, boolean fromUser) {
                toneFrequency = frequencyForProgress(progress);
                renderToneFrequency();
            }

            @Override
            public void onStartTrackingTouch(SeekBar seekBar) {
            }

            @Override
            public void onStopTrackingTouch(SeekBar seekBar) {
            }
        });
        findViewById(R.id.tonePreset100).setOnClickListener(v -> setToneFrequency(100));
        findViewById(R.id.tonePreset440).setOnClickListener(v -> setToneFrequency(440));
        findViewById(R.id.tonePreset1000).setOnClickListener(v -> setToneFrequency(1000));
        findViewById(R.id.tonePreset10000).setOnClickListener(v -> setToneFrequency(10000));
        toneToggleButton.setOnClickListener(v -> {
            if (tonePlaying) {
                stopTone();
            } else {
                startTone();
            }
            renderToneButton();
        });
        renderToneFrequency();

        gpsStatus = findViewById(R.id.gpsStatus);
        gpsSpeedValue = findViewById(R.id.gpsSpeedValue);
        gpsRows = findViewById(R.id.gpsRows);
        gpsPermissionButton = findViewById(R.id.gpsPermissionButton);
        gpsCopyButton = findViewById(R.id.gpsCopyButton);
        gpsMapsButton = findViewById(R.id.gpsMapsButton);
        locationManager = getSystemService(LocationManager.class);
        gpsPermissionButton.setOnClickListener(v -> requestPermissions(
                new String[]{Manifest.permission.ACCESS_FINE_LOCATION,
                        Manifest.permission.ACCESS_COARSE_LOCATION},
                REQ_LOCATION));
        gpsCopyButton.setOnClickListener(v -> copyGpsCoordinates());
        gpsMapsButton.setOnClickListener(v -> openGpsInMaps());

        sportStatus = findViewById(R.id.sportStatus);
        sportDistance = findViewById(R.id.sportDistance);
        sportRows = findViewById(R.id.sportRows);
        sportStartButton = findViewById(R.id.sportStartButton);
        sportFinishButton = findViewById(R.id.sportFinishButton);
        sportExportGpxButton = findViewById(R.id.sportExportGpxButton);
        sportExportCsvButton = findViewById(R.id.sportExportCsvButton);
        sportStartButton.setOnClickListener(v -> onSportStartPause());
        sportFinishButton.setOnClickListener(v -> finishSport());
        sportExportGpxButton.setOnClickListener(v -> exportSport(true));
        sportExportCsvButton.setOnClickListener(v -> exportSport(false));
        sportExportAllGpxButton =
                findViewById(R.id.sportExportAllGpxButton);
        sportExportAllCsvButton =
                findViewById(R.id.sportExportAllCsvButton);
        sportHistoryRows = findViewById(R.id.sportHistoryRows);
        sportExportAllGpxButton.setOnClickListener(
                v -> exportAllSportHistory(true));
        sportExportAllCsvButton.setOnClickListener(
                v -> exportAllSportHistory(false));
        sportBackupSwitch = findViewById(R.id.sportBackupSwitch);
        sportBackupSwitch.setChecked(sportBackupEnabled());
        sportBackupSwitch.setOnCheckedChangeListener(
                (buttonView, isChecked) ->
                        onSportBackupToggled(isChecked));
        sportCallback = new SportService.ActionCallback() {
            @Override
            public void onPauseResume() {
                runOnUiThread(() -> onSportNotificationPauseResume());
            }

            @Override
            public void onFinish() {
                runOnUiThread(() -> finishSport());
            }
        };
        SportService.callback = sportCallback;
        // Records must sit in the root the backup toggle selects
        // before the session is restored (upgrade migration and
        // half-finished toggle moves merge here, newer copy wins).
        reconcileSportStorage();
        restoreSportSession();

        initHomeToolList();

        magnetValue = findViewById(R.id.magnetValue);
        magnetStrength = findViewById(R.id.magnetStrength);
        magnetAxes = findViewById(R.id.magnetAxes);

        nfcStatus = findViewById(R.id.nfcStatus);
        nfcRows = findViewById(R.id.nfcRows);
        nfcCopyUidButton = findViewById(R.id.nfcCopyUidButton);
        nfcSettingsButton = findViewById(R.id.nfcSettingsButton);
        // Null on phones without NFC hardware; every use checks.
        nfcAdapter = NfcAdapter.getDefaultAdapter(this);
        nfcCopyUidButton.setOnClickListener(v -> copyNfcUid());
        nfcSettingsButton.setOnClickListener(v -> openNfcSettings());

        registerBluetoothReceiver();
        registerPhoneBatteryReceiver();

        // Restore the screen the user was on before recreation.
        if (savedInstanceState != null) {
            int restored = savedInstanceState.getInt(STATE_SCREEN, SCREEN_HOME);
            switch (restored) {
                case SCREEN_BLUETOOTH:
                    showBluetoothTool();
                    break;
                case SCREEN_PHONE_BATTERY:
                    showPhoneBatteryTool();
                    break;
                case SCREEN_WIFI:
                    showWifiTool();
                    break;
                case SCREEN_STORAGE:
                    showStorageTool();
                    break;
                case SCREEN_LEVEL:
                    showLevelTool();
                    break;
                case SCREEN_FLASHLIGHT:
                    showFlashlightTool();
                    break;
                case SCREEN_DEVICE:
                    showDeviceTool();
                    break;
                case SCREEN_SCREEN_TEST:
                    showScreenTestTool();
                    break;
                case SCREEN_TONE:
                    showToneTool();
                    break;
                case SCREEN_MAGNET:
                    showMagnetTool();
                    break;
                case SCREEN_GPS:
                    showGpsTool();
                    break;
                case SCREEN_TAIWAN:
                    showTaiwanTool();
                    break;
                case SCREEN_NFC:
                    showNfcTool();
                    break;
                case SCREEN_APPS:
                    showAppsTool();
                    break;
                case SCREEN_STORAGE_ANALYSIS:
                    showStorageAnalysisTool();
                    break;
                case SCREEN_HARDWARE:
                    showHardwareTool();
                    break;
                case SCREEN_SPORT:
                case SCREEN_SPORT_MAP:
                    // Map needs a record context; after recreation
                    // land back on the sport page list.
                    showSportTool();
                    break;
                default:
                    showHome();
                    break;
            }
        }
    }

    @Override
    protected void onSaveInstanceState(Bundle outState) {
        super.onSaveInstanceState(outState);
        outState.putInt(STATE_SCREEN, currentScreen);
    }

    /**
     * Hide every screen and stop per-tool live updates (Wi-Fi callback,
     * storage auto-refresh, sensors, torch). Called before showing any
     * screen, so leaving a tool always releases what it was holding.
     */
    private void hideAllScreens() {
        unregisterWifiCallback();
        mainHandler.removeCallbacks(storageRefreshRunnable);
        unregisterSensors();
        stopSos();
        if (torchOn) {
            setTorch(false, false);
        }
        unregisterTorchCallback();
        unregisterAllSensors();
        unregisterMagnet();
        stopGps();
        stopTone();
        exitColorTest();
        disableNfcReader();
        // Leaving the page stops a duplicate scan: hashing can run
        // for minutes and must not burn battery in the background.
        cancelDuplicateScan();
        homeLayout.setVisibility(View.GONE);
        bluetoothLayout.setVisibility(View.GONE);
        phoneBatteryLayout.setVisibility(View.GONE);
        wifiLayout.setVisibility(View.GONE);
        storageLayout.setVisibility(View.GONE);
        levelLayout.setVisibility(View.GONE);
        flashlightLayout.setVisibility(View.GONE);
        deviceLayout.setVisibility(View.GONE);
        screenTestLayout.setVisibility(View.GONE);
        toneLayout.setVisibility(View.GONE);
        magnetLayout.setVisibility(View.GONE);
        gpsLayout.setVisibility(View.GONE);
        sportLayout.setVisibility(View.GONE);
        sportMapLayout.setVisibility(View.GONE);
        taiwanLayout.setVisibility(View.GONE);
        nfcLayout.setVisibility(View.GONE);
        appsLayout.setVisibility(View.GONE);
        storageAnalysisLayout.setVisibility(View.GONE);
        hardwareLayout.setVisibility(View.GONE);
        destroySportMapWebView();
    }

    private void showHome() {
        currentScreen = SCREEN_HOME;
        hideAllScreens();
        reorderHomeCards();
        homeLayout.setVisibility(View.VISIBLE);
    }

    // ---------- Home list: recent first + search ----------

    private void initHomeToolList() {
        int[] cardIds = {
                R.id.bluetoothToolCard, R.id.phoneBatteryToolCard,
                R.id.wifiToolCard, R.id.storageToolCard, R.id.levelToolCard,
                R.id.flashlightToolCard, R.id.deviceToolCard,
                R.id.screenTestToolCard, R.id.toneToolCard,
                R.id.magnetToolCard, R.id.gpsToolCard, R.id.sportToolCard,
                R.id.taiwanToolCard, R.id.nfcToolCard,
                R.id.appsToolCard, R.id.storageAnalysisToolCard,
                R.id.hardwareToolCard};
        int[] screens = {
                SCREEN_BLUETOOTH, SCREEN_PHONE_BATTERY, SCREEN_WIFI,
                SCREEN_STORAGE, SCREEN_LEVEL, SCREEN_FLASHLIGHT,
                SCREEN_DEVICE, SCREEN_SCREEN_TEST, SCREEN_TONE,
                SCREEN_MAGNET, SCREEN_GPS, SCREEN_SPORT, SCREEN_TAIWAN,
                SCREEN_NFC, SCREEN_APPS, SCREEN_STORAGE_ANALYSIS,
                SCREEN_HARDWARE};
        for (int i = 0; i < cardIds.length; i++) {
            toolCards.add(findViewById(cardIds[i]));
            toolCardScreens.add(screens[i]);
        }
        toolSearchInput = findViewById(R.id.toolSearchInput);
        toolSearchInput.addTextChangedListener(new TextWatcher() {
            @Override
            public void beforeTextChanged(CharSequence s, int start,
                    int count, int after) {
            }

            @Override
            public void onTextChanged(CharSequence s, int start,
                    int before, int count) {
                applyToolSearchFilter();
            }

            @Override
            public void afterTextChanged(Editable s) {
            }
        });
        reorderHomeCards();
    }

    private void markToolUsed(int screen) {
        getSharedPreferences("tool_usage", MODE_PRIVATE).edit()
                .putLong("screen_" + screen, System.currentTimeMillis())
                .apply();
    }

    /**
     * Most recently used tool on top; the rest by last-used time,
     * never-used tools keep their original order at the bottom.
     */
    private void reorderHomeCards() {
        if (toolCards.isEmpty()) {
            return;
        }
        SharedPreferences prefs =
                getSharedPreferences("tool_usage", MODE_PRIVATE);
        List<Integer> order = new ArrayList<>();
        for (int i = 0; i < toolCards.size(); i++) {
            order.add(i);
        }
        Collections.sort(order, (a, b) -> {
            long ta = prefs.getLong("screen_" + toolCardScreens.get(a), 0);
            long tb = prefs.getLong("screen_" + toolCardScreens.get(b), 0);
            if (ta != tb) {
                return Long.compare(tb, ta);
            }
            return Integer.compare(a, b);
        });
        LinearLayout home = (LinearLayout) homeLayout;
        for (View card : toolCards) {
            home.removeView(card);
        }
        for (int index : order) {
            home.addView(toolCards.get(index));
        }
        applyToolSearchFilter();
    }

    private void applyToolSearchFilter() {
        if (toolSearchInput == null) {
            return;
        }
        String query = toolSearchInput.getText().toString()
                .trim().toLowerCase(Locale.ROOT);
        for (View card : toolCards) {
            if (query.isEmpty()) {
                card.setVisibility(View.VISIBLE);
                continue;
            }
            StringBuilder text = new StringBuilder();
            if (card instanceof ViewGroup) {
                ViewGroup group = (ViewGroup) card;
                for (int i = 0; i < group.getChildCount(); i++) {
                    View child = group.getChildAt(i);
                    if (child instanceof TextView) {
                        text.append(((TextView) child).getText()).append(' ');
                    }
                }
            }
            card.setVisibility(text.toString().toLowerCase(Locale.ROOT)
                    .contains(query) ? View.VISIBLE : View.GONE);
        }
    }

    private void showBluetoothTool() {
        currentScreen = SCREEN_BLUETOOTH;
        markToolUsed(SCREEN_BLUETOOTH);
        hideAllScreens();
        bluetoothLayout.setVisibility(View.VISIBLE);
        resetBleBatteryAttempts();
        refreshBluetooth(true);
    }

    private void showPhoneBatteryTool() {
        currentScreen = SCREEN_PHONE_BATTERY;
        markToolUsed(SCREEN_PHONE_BATTERY);
        hideAllScreens();
        phoneBatteryLayout.setVisibility(View.VISIBLE);
        refreshPhoneBattery();
    }

    private void showWifiTool() {
        currentScreen = SCREEN_WIFI;
        markToolUsed(SCREEN_WIFI);
        hideAllScreens();
        wifiLayout.setVisibility(View.VISIBLE);
        registerWifiCallback();
        renderWifi();
    }

    private void showStorageTool() {
        currentScreen = SCREEN_STORAGE;
        markToolUsed(SCREEN_STORAGE);
        hideAllScreens();
        storageLayout.setVisibility(View.VISIBLE);
        renderStorage();
        mainHandler.removeCallbacks(storageRefreshRunnable);
        mainHandler.postDelayed(storageRefreshRunnable, 3000);
    }

    private void showLevelTool() {
        currentScreen = SCREEN_LEVEL;
        markToolUsed(SCREEN_LEVEL);
        hideAllScreens();
        levelLayout.setVisibility(View.VISIBLE);
        registerSensors();
        renderLevel();
        renderCompass();
    }

    private void showFlashlightTool() {
        currentScreen = SCREEN_FLASHLIGHT;
        markToolUsed(SCREEN_FLASHLIGHT);
        hideAllScreens();
        flashlightLayout.setVisibility(View.VISIBLE);
        registerTorchCallback();
        renderFlashlight();
    }

    private void showDeviceTool() {
        currentScreen = SCREEN_DEVICE;
        markToolUsed(SCREEN_DEVICE);
        hideAllScreens();
        deviceLayout.setVisibility(View.VISIBLE);
        renderDeviceInfo();
        buildSensorList();
        registerAllSensors();
    }

    private void showScreenTestTool() {
        currentScreen = SCREEN_SCREEN_TEST;
        markToolUsed(SCREEN_SCREEN_TEST);
        hideAllScreens();
        screenTestLayout.setVisibility(View.VISIBLE);
    }

    private void showToneTool() {
        currentScreen = SCREEN_TONE;
        markToolUsed(SCREEN_TONE);
        hideAllScreens();
        toneLayout.setVisibility(View.VISIBLE);
        renderToneFrequency();
        renderToneButton();
    }

    private void showMagnetTool() {
        currentScreen = SCREEN_MAGNET;
        markToolUsed(SCREEN_MAGNET);
        hideAllScreens();
        magnetLayout.setVisibility(View.VISIBLE);
        if (magneticSensor == null) {
            magnetValue.setText("不支援");
            magnetStrength.setText("呢部機冇磁力感應器，用唔到磁力計。");
            magnetAxes.setText("");
        } else {
            magnetValue.setText("載入緊…");
            registerMagnet();
        }
    }

    private void showGpsTool() {
        currentScreen = SCREEN_GPS;
        gpsMaxSpeedKmh = 0;
        prevLocationForSpeed = null;
        markToolUsed(SCREEN_GPS);
        hideAllScreens();
        gpsLayout.setVisibility(View.VISIBLE);
        startGps();
    }

    private void showSportTool() {
        currentScreen = SCREEN_SPORT;
        markToolUsed(SCREEN_SPORT);
        hideAllScreens();
        sportLayout.setVisibility(View.VISIBLE);
        if (sportBackupSwitch != null) {
            sportBackupSwitch.setChecked(sportBackupEnabled());
        }
        renderSport();
        renderSportHistory();
    }

    private void showNfcTool() {
        currentScreen = SCREEN_NFC;
        markToolUsed(SCREEN_NFC);
        hideAllScreens();
        nfcLayout.setVisibility(View.VISIBLE);
        // If this ran from onCreate (screen restore) reader mode
        // may not stick yet; onResume re-enables it.
        startNfcReader();
    }

    private void showAppsTool() {
        currentScreen = SCREEN_APPS;
        markToolUsed(SCREEN_APPS);
        hideAllScreens();
        appsLayout.setVisibility(View.VISIBLE);
        if (!appsBuilt) {
            buildAppsUi();
            appsBuilt = true;
        }
        if (appEntries.isEmpty() && !appsLoading) {
            loadApps();
        } else {
            renderApps();
        }
    }

    private void showStorageAnalysisTool() {
        currentScreen = SCREEN_STORAGE_ANALYSIS;
        markToolUsed(SCREEN_STORAGE_ANALYSIS);
        hideAllScreens();
        storageAnalysisLayout.setVisibility(View.VISIBLE);
        if (!storageAnalysisBuilt) {
            buildStorageAnalysisUi();
            storageAnalysisBuilt = true;
        }
        if (mediaEntries.isEmpty() && !saLoading) {
            loadStorageAnalysis();
        } else {
            renderStorageAnalysis();
        }
    }

    private void showHardwareTool() {
        currentScreen = SCREEN_HARDWARE;
        markToolUsed(SCREEN_HARDWARE);
        hideAllScreens();
        hardwareLayout.setVisibility(View.VISIBLE);
        renderHardware();
    }

    @Override
    public void onBackPressed() {
        if (colorTestOverlay != null) {
            exitColorTest();
        } else if (currentScreen == SCREEN_SPORT_MAP) {
            showSportTool();
        } else if (currentScreen != SCREEN_HOME) {
            showHome();
        } else {
            super.onBackPressed();
        }
    }

    @Override
    protected void onResume() {
        super.onResume();
        registerNfcStateReceiver();
        if (bluetoothLayout.getVisibility() == View.VISIBLE
                && hasBluetoothPermission()) {
            // Returning to the app: allow one fresh BLE battery attempt
            // per device instead of keeping an earlier failure forever.
            resetBleBatteryAttempts();
            refreshBluetooth(false);
        }
        if (phoneBatteryLayout.getVisibility() == View.VISIBLE) {
            refreshPhoneBattery();
        }
        if (currentScreen == SCREEN_WIFI) {
            registerWifiCallback();
            renderWifi();
        } else if (currentScreen == SCREEN_STORAGE) {
            renderStorage();
            mainHandler.removeCallbacks(storageRefreshRunnable);
            mainHandler.postDelayed(storageRefreshRunnable, 3000);
        } else if (currentScreen == SCREEN_LEVEL) {
            registerSensors();
        } else if (currentScreen == SCREEN_FLASHLIGHT) {
            registerTorchCallback();
            renderFlashlight();
        } else if (currentScreen == SCREEN_DEVICE) {
            renderDeviceInfo();
            registerAllSensors();
        } else if (currentScreen == SCREEN_MAGNET) {
            registerMagnet();
        } else if (currentScreen == SCREEN_GPS) {
            startGps();
        } else if (currentScreen == SCREEN_NFC) {
            // Also re-checks NFC on/off, e.g. returning from the
            // system NFC settings page.
            startNfcReader();
        } else if (currentScreen == SCREEN_APPS && appsBuilt
                && !appEntries.isEmpty() && !appsLoading) {
            // Returning from uninstall / app settings: the list
            // may have changed underneath us.
            loadApps();
        } else if (currentScreen == SCREEN_STORAGE_ANALYSIS
                && storageAnalysisBuilt && !mediaEntries.isEmpty()
                && !saLoading
                && (!saHasLoaded
                        || mediaPermissionState() != saLastPermissionState
                        || System.currentTimeMillis() - saLastLoadMs
                                > 5 * 60 * 1000L)) {
            // Only rescan on return when the media permission
            // state changed or the data is over 5 minutes old;
            // a quick trip to view a file keeps the existing
            // results (incl. duplicate scan) untouched. The
            // 重新掃描 button still forces a rescan any time.
            loadStorageAnalysis();
        } else if (currentScreen == SCREEN_HARDWARE) {
            // Frequency / thermal / uptime / signal go stale while
            // backgrounded; re-read them on return.
            renderHardware();
        }
    }

    @Override
    protected void onPause() {
        // Backgrounded: release live updates and never leave the torch
        // burning (or SOS blinking) while the user is not looking.
        unregisterWifiCallback();
        mainHandler.removeCallbacks(storageRefreshRunnable);
        unregisterSensors();
        stopSos();
        if (torchOn) {
            setTorch(false, false);
        }
        unregisterTorchCallback();
        unregisterAllSensors();
        unregisterMagnet();
        stopGps();
        stopTone();
        exitColorTest();
        disableNfcReader();
        cancelDuplicateScan();
        unregisterNfcStateReceiver();
        super.onPause();
    }

    @Override
    protected void onDestroy() {
        if (bluetoothReceiver != null) {
            try {
                unregisterReceiver(bluetoothReceiver);
            } catch (IllegalArgumentException ignored) {
            }
        }
        for (BluetoothGatt gatt : openGatts) {
            try {
                gatt.close();
            } catch (Exception ignored) {
            }
        }
        openGatts.clear();
        gattInFlight.clear();
        gattAddresses.clear();
        if (phoneBatteryReceiver != null) {
            try {
                unregisterReceiver(phoneBatteryReceiver);
            } catch (IllegalArgumentException ignored) {
            }
        }
        unregisterWifiCallback();
        mainHandler.removeCallbacks(storageRefreshRunnable);
        unregisterSensors();
        stopSos();
        if (torchOn) {
            setTorch(false, false);
        }
        unregisterTorchCallback();
        unregisterAllSensors();
        unregisterMagnet();
        stopTone();
        exitColorTest();
        disableNfcReader();
        // Background loaders must not post into a dead Activity.
        appsLoadGeneration++;
        saLoadGeneration++;
        cancelDuplicateScan();
        // Sport: never leave an orphaned recording running on a dead
        // Activity. Freeze a live recording as paused and persist it;
        // relaunch restores it for resume/export. (Process death
        // without onDestroy is covered by the persisted session,
        // which auto-resumes on relaunch.)
        mainHandler.removeCallbacks(sportTickRunnable);
        if (locationManager != null) {
            try {
                locationManager.removeUpdates(sportListener);
            } catch (Exception ignored) {
            }
        }
        if (sportState == SPORT_RECORDING) {
            sportElapsedBaseMs += SystemClock.elapsedRealtime()
                    - sportSegmentStartMs;
            sportState = SPORT_PAUSED;
            sportNeedSegmentBreak = true;
        }
        if (sportState == SPORT_PAUSED
                || sportState == SPORT_FINISHED) {
            persistSportMeta();
        }
        destroySportMapWebView();
        SportService.stop(this);
        if (SportService.callback == sportCallback) {
            SportService.callback = null;
        }
        super.onDestroy();
    }


    // ---------- Phone battery ----------

    private void registerPhoneBatteryReceiver() {
        phoneBatteryReceiver = new BroadcastReceiver() {
            @Override
            public void onReceive(Context context, Intent intent) {
                if (phoneBatteryLayout.getVisibility() == View.VISIBLE) {
                    renderPhoneBattery(intent);
                }
            }
        };
        IntentFilter filter = new IntentFilter(Intent.ACTION_BATTERY_CHANGED);
        if (Build.VERSION.SDK_INT >= 33) {
            registerReceiver(phoneBatteryReceiver, filter, Context.RECEIVER_EXPORTED);
        } else {
            registerReceiver(phoneBatteryReceiver, filter);
        }
    }

    private void refreshPhoneBattery() {
        Intent sticky = registerReceiver(null,
                new IntentFilter(Intent.ACTION_BATTERY_CHANGED));
        renderPhoneBattery(sticky);
    }

    private void renderPhoneBattery(Intent intent) {
        if (intent == null) {
            phoneBatteryPercent.setText("--%");
            phoneBatteryStatus.setText("讀唔到電池資料");
            phoneBatteryRows.removeAllViews();
            return;
        }

        int level = intent.getIntExtra(BatteryManager.EXTRA_LEVEL, -1);
        int scale = intent.getIntExtra(BatteryManager.EXTRA_SCALE, -1);
        int percent = (level >= 0 && scale > 0) ? Math.round(level * 100f / scale) : -1;
        phoneBatteryPercent.setText(percent >= 0 ? percent + "%" : "--%");

        int status = intent.getIntExtra(BatteryManager.EXTRA_STATUS, -1);
        int plugged = intent.getIntExtra(BatteryManager.EXTRA_PLUGGED, 0);
        phoneBatteryStatus.setText(batteryStatusText(status, plugged));

        BatteryManager manager = getSystemService(BatteryManager.class);

        phoneBatteryRows.removeAllViews();
        addBatteryRow("健康狀態", batteryHealthText(
                intent.getIntExtra(BatteryManager.EXTRA_HEALTH, -1)));
        int temperature = intent.getIntExtra(BatteryManager.EXTRA_TEMPERATURE, Integer.MIN_VALUE);
        addBatteryRow("溫度", temperature != Integer.MIN_VALUE
                ? String.format(Locale.getDefault(), "%.1f°C", temperature / 10f) : "未知");
        int voltage = intent.getIntExtra(BatteryManager.EXTRA_VOLTAGE, -1);
        addBatteryRow("電壓", voltage > 0
                ? String.format(Locale.getDefault(), "%.3f V", voltage / 1000f) : "未知");
        addBatteryRow("電池類型", valueOrUnknown(
                intent.getStringExtra(BatteryManager.EXTRA_TECHNOLOGY)));

        if (manager != null) {
            int currentNow = manager.getIntProperty(
                    BatteryManager.BATTERY_PROPERTY_CURRENT_NOW);
            if (currentNow != Integer.MIN_VALUE && currentNow != 0) {
                addBatteryRow("即時電流", String.format(Locale.getDefault(),
                        "%.0f mA", Math.abs(currentNow) / 1000f));
            }
            int chargeCounter = manager.getIntProperty(
                    BatteryManager.BATTERY_PROPERTY_CHARGE_COUNTER);
            if (chargeCounter != Integer.MIN_VALUE && chargeCounter > 0) {
                addBatteryRow("剩餘電量", String.format(Locale.getDefault(),
                        "%.0f mAh", chargeCounter / 1000f));
            }
            addBatteryHealthRows(manager, percent);
            if (Build.VERSION.SDK_INT >= 28) {
                long remainingMs = manager.computeChargeTimeRemaining();
                if (remainingMs > 0) {
                    addBatteryRow("預計充滿需時", formatDuration(remainingMs));
                }
            }
        }
    }

    /**
     * Battery health % is not exposed directly by Android, so estimate
     * it: full-charge capacity ≈ remaining charge counter / level%,
     * compared with the design capacity from PowerProfile. Most
     * accurate near full charge, so the best (highest-level) estimate
     * is remembered and shown when the battery is low.
     */
    private void addBatteryHealthRows(BatteryManager manager, int percent) {
        double designMah = designCapacityMah();
        int chargeCounter = manager.getIntProperty(
                BatteryManager.BATTERY_PROPERTY_CHARGE_COUNTER);
        Double health = null;
        double estFullMah = 0;
        boolean fromSaved = false;
        if (designMah > 0 && chargeCounter > 0 && percent > 0) {
            estFullMah = chargeCounter / 1000.0 / (percent / 100.0);
            double h = estFullMah / designMah * 100.0;
            if (h >= 40 && h <= 115) {
                health = h;
                if (percent >= 85) {
                    getSharedPreferences("battery_health", MODE_PRIVATE)
                            .edit()
                            .putFloat("health", (float) h)
                            .putFloat("est_full_mah", (float) estFullMah)
                            .putInt("at_percent", percent)
                            .apply();
                }
            }
        }
        if ((health == null || percent < 50)) {
            SharedPreferences prefs =
                    getSharedPreferences("battery_health", MODE_PRIVATE);
            float saved = prefs.getFloat("health", -1);
            if (saved > 0) {
                health = (double) saved;
                estFullMah = prefs.getFloat("est_full_mah", 0);
                fromSaved = true;
            }
        }
        if (health != null) {
            String note = fromSaved
                    ? "（上次高電量時估算）"
                    : (percent < 85 ? "（充到 85% 以上估算較準）" : "");
            addBatteryRow("電池健康度（估算）", String.format(
                    Locale.getDefault(), "%.0f%%%s", health, note));
            if (designMah > 0 && estFullMah > 0) {
                addBatteryRow("容量（估算滿電 / 設計）", String.format(
                        Locale.getDefault(), "%.0f / %.0f mAh",
                        estFullMah, designMah));
            }
        } else if (designMah > 0) {
            addBatteryRow("電池健康度（估算）",
                    "暫時估算唔到（部機冇回報剩餘電量計數）");
            addBatteryRow("設計容量", String.format(
                    Locale.getDefault(), "%.0f mAh", designMah));
        } else {
            addBatteryRow("電池健康度（估算）",
                    "讀唔到（部機冇公開設計容量）");
        }
    }

    /** Design battery capacity in mAh via hidden PowerProfile, or -1. */
    private double designCapacityMah() {
        try {
            Class<?> clazz = Class.forName("com.android.internal.os.PowerProfile");
            Object profile = clazz.getConstructor(Context.class)
                    .newInstance(this);
            Method method = clazz.getMethod("getBatteryCapacity");
            double mah = (Double) method.invoke(profile);
            if (mah >= 500 && mah <= 20000) {
                return mah;
            }
        } catch (Exception ignored) {
        }
        return -1;
    }

    private void addBatteryRow(String label, String value) {
        TextView row = new TextView(this);
        row.setText(label + "：" + value);
        row.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
        row.setTextColor(getColor(R.color.md_on_surface));
        row.setBackgroundResource(R.drawable.bg_device);
        int pad = dp(14);
        row.setPadding(pad, pad, pad, pad);
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(8);
        row.setLayoutParams(params);
        phoneBatteryRows.addView(row);
    }

    private String batteryStatusText(int status, int plugged) {
        String base;
        switch (status) {
            case BatteryManager.BATTERY_STATUS_CHARGING:
                base = "充電中";
                break;
            case BatteryManager.BATTERY_STATUS_FULL:
                base = "已充滿";
                break;
            case BatteryManager.BATTERY_STATUS_DISCHARGING:
                base = "使用中（放電）";
                break;
            case BatteryManager.BATTERY_STATUS_NOT_CHARGING:
                base = "未充電";
                break;
            default:
                base = "狀態未知";
                break;
        }
        switch (plugged) {
            case BatteryManager.BATTERY_PLUGGED_AC:
                return base + " ・ AC 充電";
            case BatteryManager.BATTERY_PLUGGED_USB:
                return base + " ・ USB 充電";
            case BatteryManager.BATTERY_PLUGGED_WIRELESS:
                return base + " ・ 無線充電";
            default:
                return base;
        }
    }

    private String batteryHealthText(int health) {
        switch (health) {
            case BatteryManager.BATTERY_HEALTH_GOOD:
                return "良好";
            case BatteryManager.BATTERY_HEALTH_OVERHEAT:
                return "過熱";
            case BatteryManager.BATTERY_HEALTH_DEAD:
                return "已損壞";
            case BatteryManager.BATTERY_HEALTH_OVER_VOLTAGE:
                return "電壓過高";
            case BatteryManager.BATTERY_HEALTH_COLD:
                return "過冷";
            case BatteryManager.BATTERY_HEALTH_UNSPECIFIED_FAILURE:
                return "異常";
            default:
                return "未知";
        }
    }

    private String valueOrUnknown(String value) {
        return value != null && !value.trim().isEmpty() ? value : "未知";
    }

    private String formatDuration(long ms) {
        long totalMinutes = ms / 60000;
        long hours = totalMinutes / 60;
        long minutes = totalMinutes % 60;
        return hours > 0 ? hours + " 小時 " + minutes + " 分鐘" : minutes + " 分鐘";
    }

    // ---------- Bluetooth ----------

    private boolean hasBluetoothPermission() {
        if (Build.VERSION.SDK_INT < 31) {
            return true;
        }
        return checkSelfPermission(Manifest.permission.BLUETOOTH_CONNECT)
                == PackageManager.PERMISSION_GRANTED;
    }

    @Override
    public void onRequestPermissionsResult(int requestCode, String[] permissions,
                                           int[] grantResults) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults);
        if (requestCode == REQ_BLUETOOTH) {
            if (hasBluetoothPermission()) {
                refreshBluetooth(false);
            } else {
                bluetoothStatus.setText("未俾藍牙權限，列唔到設備。撳「重新整理」再俾權限。");
                bluetoothList.removeAllViews();
            }
        } else if (requestCode == REQ_LOCATION) {
            // Granted or not, re-render: with permission the SSID shows,
            // without it the explanation row and button stay.
            if (currentScreen == SCREEN_WIFI) {
                renderWifi();
            } else if (currentScreen == SCREEN_GPS) {
                startGps();
            }
            // Sport start/resume waits on this result regardless of
            // which screen is showing now.
            onSportPermissionResult();
        } else if (requestCode == REQ_MEDIA) {
            // Granted or not, reload: with permission the full
            // media set shows, without it only what is accessible.
            if (currentScreen == SCREEN_STORAGE_ANALYSIS) {
                loadStorageAnalysis();
            }
        }
    }

    private void registerBluetoothReceiver() {
        bluetoothReceiver = new BroadcastReceiver() {
            @Override
            public void onReceive(Context context, Intent intent) {
                String action = intent.getAction();
                if (ACTION_BATTERY_LEVEL_CHANGED.equals(action)) {
                    BluetoothDevice device =
                            intent.getParcelableExtra(BluetoothDevice.EXTRA_DEVICE);
                    int level = intent.getIntExtra(EXTRA_BATTERY_LEVEL, -1);
                    if (device != null && level >= 0 && level <= 100
                            && !disconnectedAddresses.contains(device.getAddress())) {
                        batteryCache.put(device.getAddress(), level);
                        renderBluetoothList();
                    }
                } else if (BluetoothDevice.ACTION_ACL_CONNECTED.equals(action)
                        || BluetoothDevice.ACTION_ACL_DISCONNECTED.equals(action)
                        || BluetoothAdapter.ACTION_STATE_CHANGED.equals(action)) {
                    if (BluetoothDevice.ACTION_ACL_CONNECTED.equals(action)) {
                        // Reconnected: drop any earlier cached value so
                        // this connection re-reads instead of showing
                        // the previous session's battery level.
                        BluetoothDevice device =
                                intent.getParcelableExtra(BluetoothDevice.EXTRA_DEVICE);
                        if (device != null) {
                            disconnectedAddresses.remove(device.getAddress());
                            gattAttempted.remove(device.getAddress());
                            batteryCache.remove(device.getAddress());
                            bleBatteryAddresses.remove(device.getAddress());
                        }
                    }
                    if (BluetoothDevice.ACTION_ACL_DISCONNECTED.equals(action)) {
                        // Let a reconnected device retry its BLE battery
                        // read, and drop its cached value so the old
                        // reading is not shown after it reconnects.
                        BluetoothDevice device =
                                intent.getParcelableExtra(BluetoothDevice.EXTRA_DEVICE);
                        if (device != null) {
                            disconnectedAddresses.add(device.getAddress());
                            gattAttempted.remove(device.getAddress());
                            batteryCache.remove(device.getAddress());
                            bleBatteryAddresses.remove(device.getAddress());
                        }
                    }
                    if (hasBluetoothPermission()) {
                        refreshBluetooth(false);
                    }
                }
            }
        };
        IntentFilter filter = new IntentFilter();
        filter.addAction(ACTION_BATTERY_LEVEL_CHANGED);
        filter.addAction(BluetoothDevice.ACTION_ACL_CONNECTED);
        filter.addAction(BluetoothDevice.ACTION_ACL_DISCONNECTED);
        filter.addAction(BluetoothAdapter.ACTION_STATE_CHANGED);
        if (Build.VERSION.SDK_INT >= 33) {
            registerReceiver(bluetoothReceiver, filter, Context.RECEIVER_EXPORTED);
        } else {
            registerReceiver(bluetoothReceiver, filter);
        }
    }

    private void refreshBluetooth(boolean requestPermissionIfNeeded) {
        if (!hasBluetoothPermission()) {
            bluetoothStatus.setText("需要藍牙權限先列到連接住嘅設備。");
            bluetoothList.removeAllViews();
            if (requestPermissionIfNeeded && Build.VERSION.SDK_INT >= 31) {
                requestPermissions(
                        new String[]{Manifest.permission.BLUETOOTH_CONNECT},
                        REQ_BLUETOOTH);
            }
            return;
        }

        BluetoothManager manager = getSystemService(BluetoothManager.class);
        BluetoothAdapter adapter = manager != null ? manager.getAdapter() : null;
        if (adapter == null) {
            bluetoothStatus.setText("呢部機冇藍牙。");
            bluetoothList.removeAllViews();
            return;
        }
        if (!adapter.isEnabled()) {
            bluetoothStatus.setText("藍牙未開，開咗先再重新整理。");
            bluetoothList.removeAllViews();
            return;
        }

        knownDevices.clear();
        connectedAddresses.clear();
        final int generation = ++refreshGeneration;
        try {
            Set<BluetoothDevice> bonded = adapter.getBondedDevices();
            if (bonded != null) {
                for (BluetoothDevice device : bonded) {
                    knownDevices.put(device.getAddress(), device);
                    if (isConnectedByReflection(device)) {
                        connectedAddresses.add(device.getAddress());
                    }
                }
            }
        } catch (SecurityException e) {
            bluetoothStatus.setText("冇藍牙權限，列唔到設備。");
            return;
        }
        renderBluetoothList();

        // Profile proxies catch connected devices the reflection check misses
        // (and devices connected but not in the bonded list). Profile 4 is
        // HID_HOST (keyboards/mice; the constant is hidden in the SDK stub,
        // so use the literal). LE_AUDIO covers newer LE Audio earbuds
        // (API 33+; the constant is inlined, and getProfileProxy just
        // returns false for it on older Android).
        int[] profiles = {BluetoothProfile.HEADSET, BluetoothProfile.A2DP,
                BluetoothProfile.GATT, 4 /* HID_HOST */,
                BluetoothProfile.LE_AUDIO, BluetoothProfile.HEARING_AID};
        for (int profile : profiles) {
            adapter.getProfileProxy(this, new BluetoothProfile.ServiceListener() {
                @Override
                public void onServiceConnected(int p, BluetoothProfile proxy) {
                    if (generation != refreshGeneration) {
                        // A newer refresh has superseded this one; ignore
                        // stale results instead of re-adding devices.
                        adapter.closeProfileProxy(p, proxy);
                        return;
                    }
                    try {
                        for (BluetoothDevice device : proxy.getConnectedDevices()) {
                            knownDevices.put(device.getAddress(), device);
                            connectedAddresses.add(device.getAddress());
                        }
                    } catch (SecurityException ignored) {
                    }
                    renderBluetoothList();
                    adapter.closeProfileProxy(p, proxy);
                }

                @Override
                public void onServiceDisconnected(int p) {
                }
            }, profile);
        }
    }

    private void renderBluetoothList() {
        if (bluetoothList == null) {
            return;
        }
        bluetoothList.removeAllViews();
        if (connectedAddresses.isEmpty()) {
            bluetoothStatus.setText("暫時冇連接住嘅藍牙設備。");
            return;
        }
        bluetoothStatus.setText("共 " + connectedAddresses.size() + " 部連接住：");

        List<BluetoothDevice> devices = new ArrayList<>();
        for (String address : connectedAddresses) {
            BluetoothDevice device = knownDevices.get(address);
            if (device != null) {
                devices.add(device);
            }
        }
        devices.sort((a, b) -> deviceName(a).compareToIgnoreCase(deviceName(b)));

        for (BluetoothDevice device : devices) {
            int battery = batteryLevel(device);
            String batteryText = battery >= 0 ? "電量 " + battery + "%" : "電量未知";
            if (battery < 0) {
                maybeReadBleBattery(device);
            }

            TextView row = new TextView(this);
            row.setText(deviceName(device) + "\n" + batteryText + " ・ " + device.getAddress());
            row.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
            row.setTextColor(getColor(R.color.md_on_surface));
            row.setTypeface(Typeface.DEFAULT);
            row.setLineSpacing(0, 1.3f);
            row.setBackgroundResource(R.drawable.bg_device);
            int pad = dp(14);
            row.setPadding(pad, pad, pad, pad);
            LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT);
            params.topMargin = dp(8);
            row.setLayoutParams(params);
            bluetoothList.addView(row);
        }
    }

    private String deviceName(BluetoothDevice device) {
        try {
            String name = device.getName();
            if (name != null && !name.trim().isEmpty()) {
                return name;
            }
        } catch (SecurityException ignored) {
        }
        return "未命名設備";
    }

    /**
     * Battery from the hidden BluetoothDevice.getBatteryLevel(), read fresh
     * on every render so the value cannot go stale; the cache (filled by
     * the battery broadcast and BLE reads) is only a fallback for devices
     * where the hidden call is unavailable.
     */
    private int batteryLevel(BluetoothDevice device) {
        try {
            Method method = device.getClass().getMethod("getBatteryLevel");
            Object result = method.invoke(device);
            if (result instanceof Integer) {
                int level = (Integer) result;
                if (level >= 0 && level <= 100) {
                    batteryCache.put(device.getAddress(), level);
                    return level;
                }
            }
        } catch (Exception ignored) {
            // Not reported by this device / not accessible on this Android version.
        }
        Integer cached = batteryCache.get(device.getAddress());
        return cached != null ? cached : -1;
    }

    private boolean isConnectedByReflection(BluetoothDevice device) {
        try {
            Method method = device.getClass().getMethod("isConnected");
            Object result = method.invoke(device);
            return Boolean.TRUE.equals(result);
        } catch (Exception ignored) {
            return false;
        }
    }

    /**
     * Forget earlier BLE battery attempts and the values they produced, so
     * the next render re-reads them. Without this, a BLE-only device keeps
     * showing its first reading: batteryLevel() returns the cached value,
     * so maybeReadBleBattery() is never called again.
     */
    private void resetBleBatteryAttempts() {
        for (String address : bleBatteryAddresses) {
            batteryCache.remove(address);
        }
        bleBatteryAddresses.clear();
        gattAttempted.clear();
    }

    /** Fallback for BLE devices: read the standard Battery Service (0x180F/0x2A19). */
    private void maybeReadBleBattery(BluetoothDevice device) {
        int type = device.getType();
        if (type != BluetoothDevice.DEVICE_TYPE_LE
                && type != BluetoothDevice.DEVICE_TYPE_DUAL) {
            return;
        }
        if (gattInFlight.contains(device.getAddress())) {
            return;
        }
        if (!gattAttempted.add(device.getAddress())) {
            return;
        }
        gattInFlight.add(device.getAddress());
        try {
            BluetoothGatt gatt = device.connectGatt(this, false, new BluetoothGattCallback() {
                @Override
                public void onConnectionStateChange(BluetoothGatt g, int status, int newState) {
                    if (newState == BluetoothProfile.STATE_CONNECTED) {
                        g.discoverServices();
                    } else if (newState == BluetoothProfile.STATE_DISCONNECTED) {
                        closeGatt(g);
                    }
                }

                @Override
                public void onServicesDiscovered(BluetoothGatt g, int status) {
                    BluetoothGattService service = g.getService(BATTERY_SERVICE);
                    BluetoothGattCharacteristic characteristic =
                            service != null ? service.getCharacteristic(BATTERY_LEVEL_CHAR) : null;
                    if (characteristic == null || !g.readCharacteristic(characteristic)) {
                        closeGatt(g);
                    }
                }

                // Android 13+ (API 33) calls this signature; the old one
                // below is deprecated there and no longer invoked, so both
                // are overridden: new for API 33+, old for API 26–32.
                @Override
                public void onCharacteristicRead(BluetoothGatt g,
                                                 BluetoothGattCharacteristic characteristic,
                                                 byte[] value,
                                                 int status) {
                    if (status == BluetoothGatt.GATT_SUCCESS
                            && BATTERY_LEVEL_CHAR.equals(characteristic.getUuid())
                            && value != null && value.length > 0) {
                        int level = value[0] & 0xFF;
                        if (level <= 100
                                && !disconnectedAddresses.contains(device.getAddress())) {
                            batteryCache.put(device.getAddress(), level);
                            bleBatteryAddresses.add(device.getAddress());
                            mainHandler.post(() -> renderBluetoothList());
                        }
                    }
                    closeGatt(g);
                }

                @Override
                public void onCharacteristicRead(BluetoothGatt g,
                                                 BluetoothGattCharacteristic characteristic,
                                                 int status) {
                    if (status == BluetoothGatt.GATT_SUCCESS
                            && BATTERY_LEVEL_CHAR.equals(characteristic.getUuid())) {
                        Integer level = characteristic.getIntValue(
                                BluetoothGattCharacteristic.FORMAT_UINT8, 0);
                        if (level != null && level >= 0 && level <= 100
                                && !disconnectedAddresses.contains(device.getAddress())) {
                            batteryCache.put(device.getAddress(), level);
                            bleBatteryAddresses.add(device.getAddress());
                            mainHandler.post(() -> renderBluetoothList());
                        }
                    }
                    closeGatt(g);
                }
            }, BluetoothDevice.TRANSPORT_LE);
            if (gatt != null) {
                openGatts.add(gatt);
                gattAddresses.put(gatt, device.getAddress());
                // Don't leave a GATT connection hanging if the device never answers.
                mainHandler.postDelayed(() -> closeGatt(gatt), 10000);
            } else {
                gattInFlight.remove(device.getAddress());
            }
        } catch (SecurityException ignored) {
            gattInFlight.remove(device.getAddress());
        }
    }

    private void closeGatt(BluetoothGatt gatt) {
        mainHandler.post(() -> {
            String address = gattAddresses.remove(gatt);
            if (address != null) {
                gattInFlight.remove(address);
            }
            if (openGatts.remove(gatt)) {
                try {
                    gatt.disconnect();
                } catch (Exception ignored) {
                }
                try {
                    gatt.close();
                } catch (Exception ignored) {
                }
            }
        });
    }

    // ---------- Taiwan travel tool ----------

    private void showTaiwanTool() {
        currentScreen = SCREEN_TAIWAN;
        markToolUsed(SCREEN_TAIWAN);
        hideAllScreens();
        taiwanLayout.setVisibility(View.VISIBLE);
        if (!taiwanBuilt) {
            buildTaiwanUi();
            taiwanBuilt = true;
        }
        loadTaiwanRateFromCache();
        updateTaiwanConversion(true);
        fetchTaiwanRate(false);
        fetchTaiwanWeather();
    }

    private LinearLayout twCard(String title) {
        LinearLayout card = new LinearLayout(this);
        card.setOrientation(LinearLayout.VERTICAL);
        card.setBackgroundResource(R.drawable.bg_card);
        card.setElevation(dp(1));
        int pad = dp(20);
        card.setPadding(pad, pad, pad, pad);
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(16);
        card.setLayoutParams(params);
        TextView heading = new TextView(this);
        heading.setText(title);
        heading.setTextSize(TypedValue.COMPLEX_UNIT_SP, 18);
        heading.setTypeface(null, Typeface.BOLD);
        heading.setTextColor(getColor(R.color.md_on_surface));
        card.addView(heading);
        taiwanContainer.addView(card);
        return card;
    }

    private TextView twText(LinearLayout parent, String text, int sp,
                            boolean variant) {
        TextView view = new TextView(this);
        view.setText(text);
        view.setTextSize(TypedValue.COMPLEX_UNIT_SP, sp);
        view.setTextColor(getColor(variant
                ? R.color.md_on_surface_variant : R.color.md_on_surface));
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(8);
        view.setLayoutParams(params);
        parent.addView(view);
        return view;
    }

    private Button twButton(LinearLayout parent, String text) {
        Button button = new Button(this);
        button.setText(text);
        button.setAllCaps(false);
        button.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
        button.setTextColor(getColor(R.color.md_on_primary));
        button.setBackgroundResource(R.drawable.bg_button_primary);
        button.setStateListAnimator(null);
        button.setMinHeight(dp(48));
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(12);
        button.setLayoutParams(params);
        parent.addView(button);
        return button;
    }

    private EditText twInput(LinearLayout parent, String hint) {
        EditText input = new EditText(this);
        input.setHint(hint);
        input.setInputType(InputType.TYPE_CLASS_NUMBER
                | InputType.TYPE_NUMBER_FLAG_DECIMAL);
        input.setTextSize(TypedValue.COMPLEX_UNIT_SP, 20);
        input.setTextColor(getColor(R.color.md_on_surface));
        input.setHintTextColor(getColor(R.color.md_on_surface_variant));
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(8);
        input.setLayoutParams(params);
        parent.addView(input);
        return input;
    }

    private void buildTaiwanUi() {
        // --- Currency converter ---
        LinearLayout fx = twCard("匯率換算 HKD ⇄ TWD");
        twRateLabel = twText(fx, "匯率載入緊…", 14, true);
        twText(fx, "港幣 HKD", 14, true);
        twHkdInput = twInput(fx, "輸入港幣金額");
        twText(fx, "新台幣 TWD", 14, true);
        twTwdInput = twInput(fx, "輸入新台幣金額");
        TextWatcher watcher = new TextWatcher() {
            @Override
            public void beforeTextChanged(CharSequence s, int a, int b,
                                          int c) {
            }

            @Override
            public void onTextChanged(CharSequence s, int a, int b, int c) {
            }

            @Override
            public void afterTextChanged(Editable s) {
                if (twSyncing) {
                    return;
                }
                updateTaiwanConversion(s == twHkdInput.getText());
            }
        };
        twHkdInput.addTextChangedListener(watcher);
        twTwdInput.addTextChangedListener(watcher);
        LinearLayout quick = new LinearLayout(this);
        quick.setOrientation(LinearLayout.HORIZONTAL);
        LinearLayout.LayoutParams quickParams =
                new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT,
                        LinearLayout.LayoutParams.WRAP_CONTENT);
        quickParams.topMargin = dp(12);
        quick.setLayoutParams(quickParams);
        fx.addView(quick);
        String[] quickLabels = {"HK$100", "HK$500", "NT$100", "NT$1000"};
        double[] quickValues = {100, 500, 100, 1000};
        for (int i = 0; i < quickLabels.length; i++) {
            Button chip = new Button(this);
            chip.setText(quickLabels[i]);
            chip.setAllCaps(false);
            chip.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14);
            chip.setTextColor(getColor(R.color.md_on_surface));
            chip.setBackgroundResource(R.drawable.bg_card_clickable);
            chip.setStateListAnimator(null);
            chip.setMinHeight(dp(48));
            LinearLayout.LayoutParams chipParams =
                    new LinearLayout.LayoutParams(0,
                            LinearLayout.LayoutParams.WRAP_CONTENT, 1f);
            if (i > 0) {
                chipParams.leftMargin = dp(8);
            }
            chip.setLayoutParams(chipParams);
            final boolean isHkd = i < 2;
            final double value = quickValues[i];
            chip.setOnClickListener(v -> {
                twSyncing = true;
                if (isHkd) {
                    twHkdInput.setText(formatAmount(value));
                } else {
                    twTwdInput.setText(formatAmount(value));
                }
                twSyncing = false;
                updateTaiwanConversion(isHkd);
            });
            quick.addView(chip);
        }
        Button refreshRate = twButton(fx, "更新匯率");
        refreshRate.setOnClickListener(v -> fetchTaiwanRate(true));
        twText(fx, "手動匯率（1 HKD = ? TWD，冇網時用）", 14, true);
        twManualRateInput = twInput(fx, "例如 4.23");
        Button applyManual = twButton(fx, "用手動匯率");
        applyManual.setOnClickListener(v -> applyManualTaiwanRate());

        // --- Weather ---
        LinearLayout weather = twCard("台灣天氣");
        LinearLayout cities = new LinearLayout(this);
        cities.setOrientation(LinearLayout.HORIZONTAL);
        LinearLayout.LayoutParams citiesParams =
                new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT,
                        LinearLayout.LayoutParams.WRAP_CONTENT);
        citiesParams.topMargin = dp(12);
        cities.setLayoutParams(citiesParams);
        weather.addView(cities);
        String[] cityNames = {"台北", "台中", "台南", "高雄"};
        double[][] cityCoords = {
                {25.0330, 121.5654}, {24.1372, 120.6869},
                {22.9999, 120.2269}, {22.6203, 120.3120}};
        for (int i = 0; i < cityNames.length; i++) {
            Button chip = new Button(this);
            chip.setText(cityNames[i]);
            chip.setAllCaps(false);
            chip.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
            chip.setTextColor(getColor(R.color.md_on_surface));
            chip.setBackgroundResource(R.drawable.bg_card_clickable);
            chip.setStateListAnimator(null);
            chip.setMinHeight(dp(48));
            LinearLayout.LayoutParams chipParams =
                    new LinearLayout.LayoutParams(0,
                            LinearLayout.LayoutParams.WRAP_CONTENT, 1f);
            if (i > 0) {
                chipParams.leftMargin = dp(8);
            }
            chip.setLayoutParams(chipParams);
            final int index = i;
            chip.setOnClickListener(v -> {
                twCityName = cityNames[index];
                twCityLat = cityCoords[index][0];
                twCityLon = cityCoords[index][1];
                twWeatherText.setText(twCityName + "天氣載入緊…");
                fetchTaiwanWeather();
            });
            cities.addView(chip);
        }
        twWeatherText = twText(weather, "台北天氣載入緊…", 16, false);
        Button refreshWeather = twButton(weather, "更新天氣");
        refreshWeather.setOnClickListener(v -> fetchTaiwanWeather());

        // --- Practical info ---
        LinearLayout info = twCard("實用資訊");
        String[][] rows = {
                {"緊急電話", "警察 110／消防救護 119／防疫專線 1922"},
                {"港人求助", "香港入境處協助在外港人 +852 1868"},
                {"電壓插頭", "110V 兩腳扁插（香港係 220V 三腳，要帶轉插；"
                        + "手機充電器多數支援 100–240V，睇清楚標籤）"},
                {"時區", "同香港一樣 UTC+8，唔使調錶"},
                {"悠遊卡 EasyCard", "捷運、巴士、便利店、部分店舖都用到，"
                        + "便利店同捷運站可買同增值，離境前可退卡（收手續費）"},
                {"退稅", "同日同店消費滿 NT$2,000，憑護照喺店內或機場"
                        + "辦退稅（部分店舖即場退，記得帶護照購物）"},
                {"小費", "一般唔使俾小費；餐廳可能收 10% 服務費"},
                {"便利店／ATM", "7-Eleven、全家周圍都有，可增值悠遊卡、"
                        + "寄行李；ATM 提款多數收手續費，"
                        + "銀聯／Visa／Mastercard 視乎銀行"},
                {"捷運注意", "車廂同月台範圍唔可以飲食，違者罰款；"
                        + "博愛座讓俾有需要嘅人"},
                {"發票", "買嘢會俾統一發票，記得攞，"
                        + "有機會中獎（兩個月開獎一次）"},
        };
        for (String[] row : rows) {
            addInfoRow(info, row[0], row[1]);
        }

        // --- Mandarin phrases ---
        LinearLayout phrases = twCard("國語常用句（撳一下複製）");
        String[][] phraseRows = {
                {"唔該／多謝", "謝謝", "xiè xie"},
                {"幾多錢？", "多少錢？", "duō shǎo qián"},
                {"埋單", "買單", "mǎi dān"},
                {"廁所喺邊？", "請問洗手間在哪裡？", "qǐng wèn xǐ shǒu jiān zài nǎ lǐ"},
                {"點去呢度？", "請問去這裡怎麼走？", "qǐng wèn qù zhè lǐ zěn me zǒu"},
                {"唔食辣", "不要辣", "bú yào là"},
                {"走冰", "去冰", "qù bīng"},
                {"手搖飲品", "半糖少冰", "bàn táng shǎo bīng"},
                {"甜度冰量", "全糖／半糖／少糖／微糖／無糖；"
                        + "正常冰／少冰／微冰／去冰", ""},
                {"唔使袋", "不用袋子，謝謝", "bú yòng dài zi, xiè xie"},
                {"可唔可以刷卡？", "可以刷卡嗎？", "kě yǐ shuā kǎ ma"},
                {"有冇素食？", "有素食嗎？", "yǒu sù shí ma"},
                {"唔好意思，借過", "不好意思，借過一下", "bù hǎo yì si, jiè guò yí xià"},
                {"幫我影張相", "可以幫我拍照嗎？", "kě yǐ bāng wǒ pāi zhào ma"},
        };
        for (String[] phrase : phraseRows) {
            String label = phrase[0] + " → " + phrase[1]
                    + (phrase[2].isEmpty() ? "" : "（" + phrase[2] + "）");
            TextView row = twText(phrases, label, 15, false);
            row.setBackgroundResource(R.drawable.bg_device);
            int pad = dp(14);
            row.setPadding(pad, pad, pad, pad);
            row.setClickable(true);
            row.setOnClickListener(v -> {
                ClipboardManager clipboard = (ClipboardManager)
                        getSystemService(Context.CLIPBOARD_SERVICE);
                if (clipboard != null) {
                    clipboard.setPrimaryClip(
                            ClipData.newPlainText("phrase", phrase[1]));
                    Toast.makeText(this, "已複製：" + phrase[1],
                            Toast.LENGTH_SHORT).show();
                }
            });
        }
    }

    private String formatAmount(double value) {
        if (value == Math.floor(value)) {
            return String.format(Locale.US, "%.0f", value);
        }
        return String.format(Locale.US, "%.2f", value);
    }

    private void loadTaiwanRateFromCache() {
        SharedPreferences prefs =
                getSharedPreferences("taiwan_tool", MODE_PRIVATE);
        twRate = prefs.getFloat("rate", 0f);
        twRateTimeMs = prefs.getLong("rate_time", 0);
        twRateManual = prefs.getBoolean("rate_manual", false);
        if (twRate <= 0) {
            twRate = 4.23; // rough fallback until first fetch succeeds
            twRateLabel.setText("未有匯率數據，暫用約 1 HKD = 4.23 TWD"
                    + "（估算，連網後自動更新）");
        } else {
            updateTaiwanRateLabel();
        }
        if (twHkdInput.getText().toString().trim().isEmpty()
                && twTwdInput.getText().toString().trim().isEmpty()) {
            twSyncing = true;
            twHkdInput.setText("100");
            twSyncing = false;
        }
    }

    private void updateTaiwanRateLabel() {
        String when = twRateTimeMs > 0
                ? new SimpleDateFormat("MM-dd HH:mm", Locale.US)
                        .format(new Date(twRateTimeMs))
                : "";
        twRateLabel.setText(String.format(Locale.US,
                "1 HKD = %.4f TWD（%s%s）", twRate,
                twRateManual ? "手動匯率" : "即時匯率",
                when.isEmpty() ? "" : "，" + when + " 更新"));
    }

    private void updateTaiwanConversion(boolean fromHkd) {
        if (twRate <= 0) {
            return;
        }
        twSyncing = true;
        try {
            if (fromHkd) {
                double hkd = parseAmount(twHkdInput);
                twTwdInput.setText(Double.isNaN(hkd) ? ""
                        : formatAmount(hkd * twRate));
            } else {
                double twd = parseAmount(twTwdInput);
                twHkdInput.setText(Double.isNaN(twd) ? ""
                        : formatAmount(twd / twRate));
            }
        } finally {
            twSyncing = false;
        }
    }

    private double parseAmount(EditText input) {
        try {
            String text = input.getText().toString().trim();
            if (text.isEmpty()) {
                return Double.NaN;
            }
            double value = Double.parseDouble(text);
            return value < 0 ? Double.NaN : value;
        } catch (NumberFormatException e) {
            return Double.NaN;
        }
    }

    private void applyManualTaiwanRate() {
        double manual = parseAmount(twManualRateInput);
        if (Double.isNaN(manual) || manual <= 0 || manual > 100) {
            Toast.makeText(this, "請輸入有效匯率，例如 4.23",
                    Toast.LENGTH_SHORT).show();
            return;
        }
        twRate = manual;
        twRateManual = true;
        twRateTimeMs = System.currentTimeMillis();
        getSharedPreferences("taiwan_tool", MODE_PRIVATE).edit()
                .putFloat("rate", (float) twRate)
                .putLong("rate_time", twRateTimeMs)
                .putBoolean("rate_manual", true)
                .apply();
        updateTaiwanRateLabel();
        updateTaiwanConversion(true);
    }

    private String fetchJson(String urlText) throws Exception {
        HttpURLConnection connection = (HttpURLConnection)
                new URL(urlText).openConnection();
        connection.setConnectTimeout(8000);
        connection.setReadTimeout(8000);
        connection.setRequestProperty("User-Agent", "kk-tools/1.28 (Android)");
        try {
            if (connection.getResponseCode() != 200) {
                throw new Exception("HTTP " + connection.getResponseCode());
            }
            StringBuilder sb = new StringBuilder();
            try (BufferedReader reader = new BufferedReader(
                    new InputStreamReader(connection.getInputStream(),
                            StandardCharsets.UTF_8))) {
                String line;
                while ((line = reader.readLine()) != null) {
                    sb.append(line);
                }
            }
            return sb.toString();
        } finally {
            connection.disconnect();
        }
    }

    private void fetchTaiwanRate(boolean userRequested) {
        if (!userRequested && twRateManual) {
            return; // keep the user's manual rate until they tap 更新匯率
        }
        if (twRateFetching) {
            return;
        }
        twRateFetching = true;
        new Thread(() -> {
            try {
                JSONObject json = new JSONObject(fetchJson(
                        "https://open.er-api.com/v6/latest/HKD"));
                double rate = json.getJSONObject("rates").getDouble("TWD");
                if (rate <= 0 || rate > 100) {
                    throw new Exception("bad rate");
                }
                mainHandler.post(() -> {
                    twRateFetching = false;
                    twRate = rate;
                    twRateManual = false;
                    twRateTimeMs = System.currentTimeMillis();
                    getSharedPreferences("taiwan_tool", MODE_PRIVATE).edit()
                            .putFloat("rate", (float) twRate)
                            .putLong("rate_time", twRateTimeMs)
                            .putBoolean("rate_manual", false)
                            .apply();
                    if (currentScreen == SCREEN_TAIWAN) {
                        updateTaiwanRateLabel();
                        updateTaiwanConversion(true);
                    }
                });
            } catch (Exception e) {
                mainHandler.post(() -> {
                    twRateFetching = false;
                    if (currentScreen == SCREEN_TAIWAN
                            && (userRequested || twRateTimeMs == 0)) {
                        twRateLabel.setText("匯率更新唔到（冇網絡？），"
                                + "用緊" + (twRateManual ? "手動" : "上次")
                                + String.format(Locale.US,
                                        "匯率 1 HKD = %.4f TWD", twRate));
                    }
                });
            }
        }).start();
    }

    private String weatherCodeText(int code) {
        switch (code) {
            case 0:
                return "晴天";
            case 1:
            case 2:
                return "大致多雲";
            case 3:
                return "陰天";
            case 45:
            case 48:
                return "有霧";
            case 51:
            case 53:
            case 55:
                return "毛毛雨";
            case 61:
            case 63:
            case 65:
                return "落雨";
            case 80:
            case 81:
            case 82:
                return "驟雨";
            case 95:
            case 96:
            case 99:
                return "雷暴";
            default:
                return "天氣代碼 " + code;
        }
    }

    private void fetchTaiwanWeather() {
        final int requestSeq = ++twWeatherRequestSeq;
        final String city = twCityName;
        final double lat = twCityLat;
        final double lon = twCityLon;
        new Thread(() -> {
            try {
                String url = "https://api.open-meteo.com/v1/forecast"
                        + "?latitude=" + lat + "&longitude=" + lon
                        + "&current=temperature_2m,weather_code"
                        + "&daily=temperature_2m_max,temperature_2m_min,"
                        + "precipitation_probability_max"
                        + "&timezone=Asia%2FTaipei&forecast_days=1";
                JSONObject json = new JSONObject(fetchJson(url));
                JSONObject current = json.getJSONObject("current");
                JSONObject daily = json.getJSONObject("daily");
                double temp = current.getDouble("temperature_2m");
                int code = current.getInt("weather_code");
                double max = daily.getJSONArray("temperature_2m_max")
                        .getDouble(0);
                double min = daily.getJSONArray("temperature_2m_min")
                        .getDouble(0);
                int rain = daily.getJSONArray(
                        "precipitation_probability_max").optInt(0, -1);
                String text = String.format(Locale.US,
                        "%s：%.0f°C %s\n今日 %.0f–%.0f°C%s",
                        city, temp, weatherCodeText(code), min, max,
                        rain >= 0 ? "，落雨機會 " + rain + "%" : "");
                mainHandler.post(() -> {
                    getSharedPreferences("taiwan_tool", MODE_PRIVATE).edit()
                            .putString("weather_text_" + city, text)
                            .putLong("weather_time",
                                    System.currentTimeMillis())
                            .apply();
                    if (currentScreen == SCREEN_TAIWAN
                            && requestSeq == twWeatherRequestSeq
                            && city.equals(twCityName)) {
                        twWeatherText.setText(text);
                    }
                });
            } catch (Exception e) {
                mainHandler.post(() -> {
                    if (currentScreen == SCREEN_TAIWAN
                            && requestSeq == twWeatherRequestSeq
                            && city.equals(twCityName)) {
                        SharedPreferences prefs = getSharedPreferences(
                                "taiwan_tool", MODE_PRIVATE);
                        String cached = prefs.getString(
                                "weather_text_" + city, "");
                        twWeatherText.setText(cached.isEmpty()
                                ? city + "天氣載入唔到（冇網絡？），"
                                        + "連網後撳更新天氣。"
                                : cached + "\n（上次數據，更新唔到）");
                    }
                });
            }
        }).start();
    }


    // ---------- Shared row style (same look as phone battery rows) ----------

    private void addInfoRow(LinearLayout parent, String label, String value) {
        TextView row = new TextView(this);
        row.setText(label + "：" + value);
        row.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
        row.setTextColor(getColor(R.color.md_on_surface));
        row.setBackgroundResource(R.drawable.bg_device);
        int pad = dp(14);
        row.setPadding(pad, pad, pad, pad);
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(8);
        row.setLayoutParams(params);
        parent.addView(row);
    }


    // ---------- NFC reader ----------

    // Reader mode (not foreground dispatch): while this page is
    // open, scans come here instead of launching other apps.
    // No FLAG_READER_SKIP_NDEF_CHECK, so the platform still does
    // the NDEF check and caches any NDEF message on the tag.
    // Toggling NFC from quick settings does not pause the activity
    // (the shade is only an overlay), so onResume alone would leave
    // the page showing a stale on/off state with reader mode dead
    // or never re-armed. Listen for adapter state changes while
    // resumed; returning from the settings page is covered by
    // onResume calling startNfcReader() again.
    private void registerNfcStateReceiver() {
        if (nfcAdapter == null || nfcStateReceiverRegistered) {
            return;
        }
        if (nfcStateReceiver == null) {
            nfcStateReceiver = new BroadcastReceiver() {
                @Override
                public void onReceive(Context context, Intent intent) {
                    int state = intent.getIntExtra(
                            NfcAdapter.EXTRA_ADAPTER_STATE,
                            NfcAdapter.STATE_OFF);
                    if ((state == NfcAdapter.STATE_ON
                            || state == NfcAdapter.STATE_OFF)
                            && currentScreen == SCREEN_NFC) {
                        startNfcReader();
                    }
                }
            };
        }
        IntentFilter filter = new IntentFilter(
                NfcAdapter.ACTION_ADAPTER_STATE_CHANGED);
        if (Build.VERSION.SDK_INT >= 33) {
            registerReceiver(nfcStateReceiver, filter,
                    Context.RECEIVER_EXPORTED);
        } else {
            registerReceiver(nfcStateReceiver, filter);
        }
        nfcStateReceiverRegistered = true;
    }

    private void unregisterNfcStateReceiver() {
        if (nfcStateReceiver != null && nfcStateReceiverRegistered) {
            try {
                unregisterReceiver(nfcStateReceiver);
            } catch (IllegalArgumentException ignored) {
            }
        }
        nfcStateReceiverRegistered = false;
    }

    private void startNfcReader() {
        if (nfcAdapter == null) {
            nfcReaderActive = false;
            nfcStatus.setText("呢部機冇 NFC 硬件，用唔到呢個工具。");
            nfcSettingsButton.setVisibility(View.GONE);
            return;
        }
        if (!nfcAdapter.isEnabled()) {
            nfcReaderActive = false;
            nfcStatusNeedsReset = true;
            nfcStatus.setText("NFC 熄咗，開返先掃到晶片。");
            nfcSettingsButton.setVisibility(View.VISIBLE);
            return;
        }
        nfcSettingsButton.setVisibility(View.GONE);
        if (lastNfcUid == null || nfcStatusNeedsReset) {
            nfcStatus.setText(
                    "準備好，將手機背面慢慢掃過晶片或者卡嘅位置…");
            nfcStatusNeedsReset = false;
        }
        try {
            nfcAdapter.enableReaderMode(this, nfcReaderCallback,
                    NfcAdapter.FLAG_READER_NFC_A
                            | NfcAdapter.FLAG_READER_NFC_B
                            | NfcAdapter.FLAG_READER_NFC_F
                            | NfcAdapter.FLAG_READER_NFC_V,
                    null);
            nfcReaderActive = true;
        } catch (Exception e) {
            nfcReaderActive = false;
            nfcStatusNeedsReset = true;
            nfcStatus.setText("開唔到 NFC 讀取模式，離開呢頁再入嚟試吓。");
        }
    }

    private void disableNfcReader() {
        if (nfcAdapter != null && nfcReaderActive) {
            try {
                nfcAdapter.disableReaderMode(this);
            } catch (Exception ignored) {
            }
        }
        nfcReaderActive = false;
    }

    private void openNfcSettings() {
        try {
            startActivity(new Intent(Settings.ACTION_NFC_SETTINGS));
        } catch (Exception e) {
            try {
                startActivity(new Intent(
                        Settings.ACTION_WIRELESS_SETTINGS));
            } catch (Exception ignored) {
                Toast.makeText(this, "開唔到系統設定，請自己去設定開 NFC",
                        Toast.LENGTH_LONG).show();
            }
        }
    }

    private void copyNfcUid() {
        if (lastNfcUid == null || lastNfcUid.isEmpty()) {
            return;
        }
        ClipboardManager clipboard =
                getSystemService(ClipboardManager.class);
        if (clipboard != null) {
            clipboard.setPrimaryClip(
                    ClipData.newPlainText("NFC UID", lastNfcUid));
            Toast.makeText(this, "已複製 UID：" + lastNfcUid,
                    Toast.LENGTH_SHORT).show();
        }
    }

    // Called on a binder thread, not the UI thread: parse the tag
    // here (connecting to read NDEF is blocking I/O), then post
    // the finished rows to the UI.
    private final NfcAdapter.ReaderCallback nfcReaderCallback = tag -> {
        final List<String[]> rows = new ArrayList<>();
        String parsedUid;
        try {
            parsedUid = describeNfcTag(tag, rows);
        } catch (Exception e) {
            // A malformed tag must not kill the callback silently;
            // show what was parsed before the failure, if anything.
            if (rows.isEmpty()) {
                rows.add(new String[]{"讀取結果",
                        "讀唔到呢張晶片，再掃一次試吓。"});
            }
            parsedUid = "";
        }
        final String uid = parsedUid;
        final String time = new SimpleDateFormat("HH:mm:ss",
                Locale.getDefault()).format(new Date());
        runOnUiThread(() -> {
            if (nfcRows == null) {
                return;
            }
            lastNfcUid = uid;
            nfcCopyUidButton.setEnabled(uid != null && !uid.isEmpty());
            nfcRows.removeAllViews();
            for (String[] row : rows) {
                addInfoRow(nfcRows, row[0], row[1]);
            }
            nfcStatusNeedsReset = false;
            nfcStatus.setText("掃到晶片 ✓（" + time
                    + "）再掃另一張，結果會更新。");
        });
    };

    /** Fills rows with label/value pairs; returns the UID text. */
    private String describeNfcTag(Tag tag, List<String[]> rows) {
        byte[] id = tag.getId();
        String uid = (id == null || id.length == 0)
                ? "" : bytesToHex(id, true, id.length);
        rows.add(new String[]{"UID", uid.isEmpty()
                ? "（冇 UID／隨機 UID）" : uid});

        String[] techs = tag.getTechList();
        List<String> techNames = new ArrayList<>();
        boolean hasNdef = false;
        boolean hasNdefFormatable = false;
        if (techs != null) {
            for (String tech : techs) {
                techNames.add(friendlyNfcTech(tech));
                if (tech.equals(Ndef.class.getName())) {
                    hasNdef = true;
                } else if (tech.equals(NdefFormatable.class.getName())) {
                    hasNdefFormatable = true;
                }
            }
        }
        rows.add(new String[]{"晶片技術", techNames.isEmpty()
                ? "未知" : String.join("、", techNames)});

        NfcA nfcA = NfcA.get(tag);
        if (nfcA != null) {
            byte[] atqa = nfcA.getAtqa();
            if (atqa != null && atqa.length > 0) {
                rows.add(new String[]{"ATQA",
                        bytesToHex(atqa, true, atqa.length)});
            }
            rows.add(new String[]{"SAK", String.format(Locale.ROOT,
                    "0x%02X", nfcA.getSak() & 0xFF)});
        }

        IsoDep isoDep = IsoDep.get(tag);
        if (isoDep != null) {
            byte[] historical = isoDep.getHistoricalBytes();
            if (historical != null && historical.length > 0) {
                rows.add(new String[]{"ISO-DEP 歷史位元組",
                        bytesToHex(historical, false, 32)});
            }
            byte[] hiLayer = isoDep.getHiLayerResponse();
            if (hiLayer != null && hiLayer.length > 0) {
                rows.add(new String[]{"ISO-DEP 高層回應",
                        bytesToHex(hiLayer, false, 32)});
            }
        }

        NdefMessage message = null;
        if (hasNdef) {
            Ndef ndef = Ndef.get(tag);
            if (ndef != null) {
                rows.add(new String[]{"NDEF 類型",
                        valueOrUnknown(ndef.getType())});
                rows.add(new String[]{"可寫入",
                        ndef.isWritable() ? "係" : "否（唯讀）"});
                rows.add(new String[]{"最大容量",
                        ndef.getMaxSize() + " bytes"});
                message = ndef.getCachedNdefMessage();
                if (message == null) {
                    try {
                        ndef.connect();
                        message = ndef.getNdefMessage();
                    } catch (Exception ignored) {
                        // Tag moved away or unreadable; the rows
                        // above still stand.
                    } finally {
                        try {
                            ndef.close();
                        } catch (IOException ignored) {
                        }
                    }
                }
            }
        }
        if (message != null && message.getRecords() != null
                && message.getRecords().length > 0) {
            for (NdefRecord record : message.getRecords()) {
                describeNdefRecord(record, rows, 0);
            }
        } else if (hasNdef) {
            rows.add(new String[]{"NDEF 資料", "讀唔到內容（可能係空卡，"
                    + "或者掃嗰陣移開咗，再掃一次試吓）"});
        } else if (hasNdefFormatable) {
            rows.add(new String[]{"NDEF 資料",
                    "未格式化，冇現成資料"});
        } else {
            rows.add(new String[]{"NDEF 資料", "冇。晶片可能用品牌自己"
                    + "嘅加密格式，普通手機讀唔明內容，"
                    + "只有品牌嘅系統先核對到。"});
        }
        return uid;
    }

    private String friendlyNfcTech(String techClassName) {
        String simple = techClassName;
        int dot = simple.lastIndexOf('.');
        if (dot >= 0) {
            simple = simple.substring(dot + 1);
        }
        switch (simple) {
            case "NfcA":
                return "NFC-A（ISO 14443-3A）";
            case "NfcB":
                return "NFC-B（ISO 14443-3B）";
            case "NfcF":
                return "NFC-F（FeliCa）";
            case "NfcV":
                return "NFC-V（ISO 15693）";
            case "IsoDep":
                return "ISO-DEP（ISO 14443-4）";
            case "Ndef":
                return "NDEF";
            case "NdefFormatable":
                return "NDEF 可格式化";
            case "MifareClassic":
                return "MIFARE Classic";
            case "MifareUltralight":
                return "MIFARE Ultralight";
            case "NfcBarcode":
                return "NFC Barcode";
            default:
                return simple;
        }
    }

    // URI record prefix codes (NFC Forum RTD_URI table).
    private static final String[] NDEF_URI_PREFIXES = {
            "", "http://www.", "https://www.", "http://", "https://",
            "tel:", "mailto:",
            "ftp://anonymous:anonymous@", "ftp://ftp.", "ftps://",
            "sftp://", "smb://", "nfs://", "ftp://", "dav://",
            "news:", "telnet://", "imap:", "rtsp://", "urn:", "pop:",
            "sip:", "sips:", "tftp:", "btspp://", "btl2cap://",
            "btgoep://", "tcpobex://", "irdaobex://", "file://",
            "urn:epc:id:", "urn:epc:tag:", "urn:epc:pat:",
            "urn:epc:raw:", "urn:epc:", "urn:nfc:"};

    private void describeNdefRecord(NdefRecord record,
            List<String[]> rows, int depth) {
        short tnf = record.getTnf();
        byte[] type = record.getType();
        byte[] payload = record.getPayload();
        if (payload == null) {
            payload = new byte[0];
        }
        String typeText = type == null ? ""
                : new String(type, StandardCharsets.UTF_8);
        if (tnf == NdefRecord.TNF_WELL_KNOWN
                && Arrays.equals(type, NdefRecord.RTD_TEXT)) {
            rows.add(new String[]{"NDEF 文字",
                    decodeNdefText(payload)});
        } else if (tnf == NdefRecord.TNF_WELL_KNOWN
                && Arrays.equals(type, NdefRecord.RTD_URI)) {
            rows.add(new String[]{"NDEF 連結",
                    decodeNdefUri(payload)});
        } else if (tnf == NdefRecord.TNF_WELL_KNOWN
                && Arrays.equals(type, NdefRecord.RTD_SMART_POSTER)
                && depth == 0) {
            try {
                NdefMessage inner = new NdefMessage(payload);
                for (NdefRecord innerRecord : inner.getRecords()) {
                    describeNdefRecord(innerRecord, rows, depth + 1);
                }
            } catch (Exception e) {
                rows.add(new String[]{"NDEF Smart Poster",
                        bytesToHex(payload, false, 32)});
            }
        } else if (tnf == NdefRecord.TNF_ABSOLUTE_URI) {
            rows.add(new String[]{"NDEF 連結", typeText});
        } else if (tnf == NdefRecord.TNF_MIME_MEDIA) {
            String value = typeText.startsWith("text/")
                    ? new String(payload, StandardCharsets.UTF_8)
                    : bytesToHex(payload, false, 32);
            rows.add(new String[]{"NDEF 資料（" + typeText + ")",
                    value});
        } else if (tnf == NdefRecord.TNF_EXTERNAL_TYPE) {
            rows.add(new String[]{"NDEF 外部類型（" + typeText + ")",
                    bytesToHex(payload, false, 32)});
        } else if (tnf == NdefRecord.TNF_EMPTY) {
            rows.add(new String[]{"NDEF 記錄", "（空）"});
        } else {
            rows.add(new String[]{"NDEF 記錄（TNF " + tnf
                    + (typeText.isEmpty() ? "" : "，" + typeText) + ")",
                    bytesToHex(payload, false, 32)});
        }
    }

    private String decodeNdefText(byte[] payload) {
        if (payload.length == 0) {
            return "（空）";
        }
        int langLength = payload[0] & 0x3F;
        boolean utf16 = (payload[0] & 0x80) != 0;
        int start = Math.min(1 + langLength, payload.length);
        return new String(payload, start, payload.length - start,
                utf16 ? StandardCharsets.UTF_16
                        : StandardCharsets.UTF_8);
    }

    private String decodeNdefUri(byte[] payload) {
        if (payload.length == 0) {
            return "（空）";
        }
        int code = payload[0] & 0xFF;
        String prefix = code < NDEF_URI_PREFIXES.length
                ? NDEF_URI_PREFIXES[code] : "";
        return prefix + new String(payload, 1, payload.length - 1,
                StandardCharsets.UTF_8);
    }

    /** Hex dump, optionally colon-separated, truncated with a note. */
    private String bytesToHex(byte[] bytes, boolean colons,
            int maxBytes) {
        if (bytes == null || bytes.length == 0) {
            return "";
        }
        int shown = Math.min(bytes.length, maxBytes);
        StringBuilder out = new StringBuilder();
        for (int i = 0; i < shown; i++) {
            if (colons && i > 0) {
                out.append(':');
            }
            out.append(String.format(Locale.ROOT, "%02X",
                    bytes[i] & 0xFF));
        }
        if (bytes.length > shown) {
            out.append("…（共 ").append(bytes.length)
                    .append(" bytes）");
        }
        return out.toString();
    }


    // ---------- GPS ----------

    private void startGps() {
        if (locationManager == null) {
            gpsStatus.setText("呢部機冇定位服務。");
            gpsPermissionButton.setVisibility(View.GONE);
            return;
        }
        if (!hasLocationPermission()) {
            gpsStatus.setText("要俾定位權限先讀到位置同高度。");
            gpsPermissionButton.setVisibility(View.VISIBLE);
            gpsRows.removeAllViews();
            gpsCopyButton.setEnabled(false);
            gpsMapsButton.setEnabled(false);
            return;
        }
        gpsPermissionButton.setVisibility(View.GONE);
        boolean gpsOn = locationManager.isProviderEnabled(
                LocationManager.GPS_PROVIDER);
        if (!gpsOn && !locationManager.isProviderEnabled(
                LocationManager.NETWORK_PROVIDER)) {
            gpsStatus.setText("定位服務熄咗，去系統設定開返定位再入嚟。");
        } else if (lastLocation == null) {
            gpsStatus.setText(gpsOn
                    ? "搜尋衛星中…去室外或者近窗位置會快啲鎖定。"
                    : "GPS 熄咗，而家用網絡定位，高度可能冇或者唔準。");
        }
        if (gpsListening) {
            renderGps();
            return;
        }
        try {
            if (gpsOn) {
                locationManager.requestLocationUpdates(
                        LocationManager.GPS_PROVIDER, 1000, 0,
                        gpsListener, Looper.getMainLooper());
            }
            if (locationManager.isProviderEnabled(
                    LocationManager.NETWORK_PROVIDER)) {
                locationManager.requestLocationUpdates(
                        LocationManager.NETWORK_PROVIDER, 5000, 0,
                        gpsListener, Looper.getMainLooper());
            }
            locationManager.registerGnssStatusCallback(
                    gnssCallback, mainHandler);
            gpsListening = true;
        } catch (SecurityException | IllegalArgumentException e) {
            gpsStatus.setText("開唔到定位：" + e.getMessage());
        }
        // Seed with last known so the page is not blank while locking.
        if (lastLocation == null) {
            try {
                Location seed = locationManager.getLastKnownLocation(
                        LocationManager.GPS_PROVIDER);
                if (seed == null) {
                    seed = locationManager.getLastKnownLocation(
                            LocationManager.NETWORK_PROVIDER);
                }
                if (seed != null) {
                    lastLocation = seed;
                }
            } catch (SecurityException ignored) {
            }
        }
        renderGps();
    }

    private void stopGps() {
        if (locationManager != null && gpsListening) {
            try {
                locationManager.removeUpdates(gpsListener);
                locationManager.unregisterGnssStatusCallback(gnssCallback);
            } catch (Exception ignored) {
            }
        }
        gpsListening = false;
    }

    private void renderGps() {
        if (lastLocation == null) {
            gpsCopyButton.setEnabled(false);
            gpsMapsButton.setEnabled(false);
            return;
        }
        Location loc = lastLocation;
        boolean isGps = LocationManager.GPS_PROVIDER.equals(loc.getProvider());
        long ageSec = Math.max(0,
                (System.currentTimeMillis() - loc.getTime()) / 1000);
        gpsStatus.setText((isGps ? "GPS 定位" : "網絡定位")
                + (ageSec > 10 ? "（" + ageSec + " 秒前嘅位置，更新中…）" : ""));
        gpsRows.removeAllViews();
        addInfoRow(gpsRows, "緯度", String.format(Locale.US,
                "%.6f° %s", Math.abs(loc.getLatitude()),
                loc.getLatitude() >= 0 ? "N" : "S"));
        addInfoRow(gpsRows, "經度", String.format(Locale.US,
                "%.6f° %s", Math.abs(loc.getLongitude()),
                loc.getLongitude() >= 0 ? "E" : "W"));
        if (loc.hasAltitude()) {
            String alt = String.format(Locale.US, "%.1f 米", loc.getAltitude());
            if (loc.hasVerticalAccuracy()) {
                alt += String.format(Locale.US, "（±%.0f 米）",
                        loc.getVerticalAccuracyMeters());
            }
            addInfoRow(gpsRows, "高度（GPS 橢球高）", alt);
        } else {
            addInfoRow(gpsRows, "高度", "未有（等 GPS 鎖定，網絡定位通常冇高度）");
        }
        if (Build.VERSION.SDK_INT >= 34 && loc.hasMslAltitude()) {
            addInfoRow(gpsRows, "海拔（平均海平面）",
                    String.format(Locale.US, "%.1f 米",
                            loc.getMslAltitudeMeters()));
        }
        if (loc.hasAccuracy()) {
            addInfoRow(gpsRows, "水平精度",
                    String.format(Locale.US, "±%.0f 米", loc.getAccuracy()));
        }
        if (gnssUsed >= 0) {
            addInfoRow(gpsRows, "衛星",
                    "用緊 " + gnssUsed + " / 見到 " + gnssTotal + " 顆");
        }
        double speedKmh = currentSpeedKmh(loc);
        gpsSpeedValue.setText(String.format(Locale.US,
                "%.1f km/h", speedKmh));
        addInfoRow(gpsRows, "時速", String.format(Locale.US,
                "%.1f km/h（最高 %.1f km/h）", speedKmh, gpsMaxSpeedKmh));
        if (loc.hasBearing()) {
            addInfoRow(gpsRows, "方向", String.format(Locale.US,
                    "%.0f°", loc.getBearing()));
        }
        addInfoRow(gpsRows, "更新時間", new SimpleDateFormat(
                "HH:mm:ss", Locale.US).format(new Date(loc.getTime())));
        gpsCopyButton.setEnabled(true);
        gpsMapsButton.setEnabled(true);
    }

    /**
     * Speed in km/h: the provider-reported speed when there is one,
     * otherwise derived from distance over time between fixes.
     * Stationary / no data reads 0.0 instead of disappearing.
     */
    private double currentSpeedKmh(Location loc) {
        double kmh = 0;
        if (loc.hasSpeed()) {
            kmh = loc.getSpeed() * 3.6;
        } else if (prevLocationForSpeed != null) {
            long dtMs = loc.getTime() - prevLocationForSpeed.getTime();
            if (dtMs >= 500 && dtMs <= 10000) {
                float dist = prevLocationForSpeed.distanceTo(loc);
                // Ignore jitter smaller than the accuracy radius.
                float acc = loc.hasAccuracy() ? loc.getAccuracy() : 0;
                if (dist > Math.max(2f, acc)) {
                    kmh = dist / (dtMs / 1000.0) * 3.6;
                }
            }
        }
        if (prevLocationForSpeed == null
                || loc.getTime() > prevLocationForSpeed.getTime()) {
            prevLocationForSpeed = loc;
        }
        if (kmh > gpsMaxSpeedKmh) {
            gpsMaxSpeedKmh = kmh;
        }
        return kmh;
    }

    private void copyGpsCoordinates() {
        if (lastLocation == null) {
            return;
        }
        ClipboardManager clipboard =
                getSystemService(ClipboardManager.class);
        if (clipboard == null) {
            return;
        }
        String text = String.format(Locale.US, "%.6f, %.6f",
                lastLocation.getLatitude(), lastLocation.getLongitude());
        clipboard.setPrimaryClip(ClipData.newPlainText("coordinates", text));
        gpsStatus.setText("已複製座標：" + text);
    }

    private void openGpsInMaps() {
        if (lastLocation == null) {
            return;
        }
        String uri = String.format(Locale.US, "geo:%.6f,%.6f?q=%.6f,%.6f",
                lastLocation.getLatitude(), lastLocation.getLongitude(),
                lastLocation.getLatitude(), lastLocation.getLongitude());
        try {
            startActivity(new Intent(Intent.ACTION_VIEW, Uri.parse(uri)));
        } catch (Exception e) {
            gpsStatus.setText("開唔到地圖 App。");
        }
    }


    // ---------- Sport record ----------
    //
    // Session persistence: sport_session.meta (small state file,
    // rewritten on state changes / periodically while recording) plus
    // sport_points.csv (one appended line per accepted point) in the
    // app-private storage dir. This lets a recording survive process
    // death, swipe-away, crash and Activity recreation; on relaunch a
    // recording session auto-resumes (with a segment break), a paused
    // or finished session is restored as-is for resume/export.
    //
    // Cloud backup toggle: backup rules XML is static, so the choice
    // is implemented by storage location. OFF (default) keeps records
    // in getNoBackupFilesDir(), which Android never backs up or
    // transfers; ON keeps them in getFilesDir(), which Auto Backup
    // and device transfer include. Toggling moves the files (see
    // SportStorage); reconcile also runs at startup so upgrades from
    // versions that stored records in filesDir, and any half-finished
    // move, self-heal.

    private boolean sportBackupEnabled() {
        return getSharedPreferences("sport_settings", MODE_PRIVATE)
                .getBoolean("cloud_backup", false);
    }

    /** Persist the toggle synchronously; false if the write failed. */
    private boolean setSportBackupEnabled(boolean enabled) {
        return getSharedPreferences("sport_settings", MODE_PRIVATE)
                .edit().putBoolean("cloud_backup", enabled).commit();
    }

    private File sportStorageDir() {
        return sportBackupEnabled()
                ? getFilesDir() : getNoBackupFilesDir();
    }

    private File sportOtherStorageDir() {
        return sportBackupEnabled()
                ? getNoBackupFilesDir() : getFilesDir();
    }

    /** Merge records from the non-selected root into the selected. */
    private boolean reconcileSportStorage() {
        return SportStorage.reconcile(sportStorageDir(),
                sportOtherStorageDir());
    }

    private void onSportBackupToggled(boolean enabled) {
        if (enabled == sportBackupEnabled()) {
            return;
        }
        if (sportState == SPORT_RECORDING) {
            // Points are being appended by path; moving files now
            // would split the recording across both roots.
            sportBackupSwitch.setChecked(!enabled);
            Toast.makeText(this,
                    "記錄緊，暫停或者完成之後先可以改備份設定。",
                    Toast.LENGTH_LONG).show();
            return;
        }
        // commit(), not apply(): the files move right after this, so
        // the choice must be on disk first. With apply() a kill in
        // between could leave the preference reverted while the
        // records already sit in the other root.
        if (!setSportBackupEnabled(enabled)) {
            // Nothing has moved yet. Restore the in-memory value to
            // match disk (commit updates memory even when the disk
            // write fails) so the switch revert below does not
            // re-enter this handler as a fresh toggle.
            setSportBackupEnabled(!enabled);
            sportBackupSwitch.setChecked(!enabled);
            Toast.makeText(this,
                    "儲存唔到備份設定，維持不變。",
                    Toast.LENGTH_LONG).show();
            return;
        }
        if (!reconcileSportStorage()) {
            if (setSportBackupEnabled(!enabled)) {
                // Roll back: restore the old choice and merge
                // everything back into the old root so nothing
                // stays split.
                reconcileSportStorage();
                sportBackupSwitch.setChecked(!enabled);
                Toast.makeText(this,
                        "搬唔到運動紀錄，備份設定維持不變。",
                        Toast.LENGTH_LONG).show();
            } else {
                // The new choice is already on disk and could not
                // be undone; keep memory, switch and files aligned
                // with it and retry the move (startup reconcile
                // also retries, newer copy wins).
                setSportBackupEnabled(enabled);
                if (!reconcileSportStorage()) {
                    Toast.makeText(this,
                            "備份設定已改，但運動紀錄未搬完，"
                                    + "重新開 app 會再試。",
                            Toast.LENGTH_LONG).show();
                    renderSportHistory();
                    return;
                }
                // Move finished on retry: fall through to the
                // normal success path below.
            }
            if (sportBackupEnabled() != enabled) {
                return;
            }
        }
        if (sportState == SPORT_PAUSED
                || sportState == SPORT_FINISHED) {
            persistSportMeta();
        }
        renderSportHistory();
        Toast.makeText(this, enabled
                ? "運動紀錄會跟 Android 備份上雲端／轉去新機。"
                : "運動紀錄只會留喺呢部手機，唔會備份。",
                Toast.LENGTH_LONG).show();
    }

    private File sportMetaFile() {
        return new File(sportStorageDir(), "sport_session.meta");
    }

    private File sportPointsFile() {
        return new File(sportStorageDir(), "sport_points.csv");
    }

    private String buildSportMeta(int state, long elapsedMs,
            long startWallMs, double totalMeters, double ascent,
            double descent, double smoothedAlt, double lastAltForGain,
            int segmentId, boolean needSegmentBreak, Boolean useMsl,
            boolean exported, int pointCount) {
        StringBuilder sb = new StringBuilder();
        sb.append("v1\n");
        sb.append(state).append('\n');
        sb.append(elapsedMs).append('\n');
        sb.append(startWallMs).append('\n');
        sb.append(totalMeters).append('\n');
        sb.append(ascent).append('\n');
        sb.append(descent).append('\n');
        sb.append(smoothedAlt).append('\n');
        sb.append(lastAltForGain).append('\n');
        sb.append(segmentId).append('\n');
        sb.append(needSegmentBreak ? 1 : 0).append('\n');
        sb.append(useMsl == null ? -1 : (useMsl ? 1 : 0)).append('\n');
        sb.append(exported ? 1 : 0).append('\n');
        sb.append(pointCount).append('\n');
        return sb.toString();
    }

    private void writeFileAtomic(File target, String content)
            throws Exception {
        File parent = target.getParentFile();
        if (parent != null && !parent.exists()) {
            parent.mkdirs();
        }
        File tmp = new File(parent, target.getName() + ".tmp");
        try (OutputStream out = new FileOutputStream(tmp)) {
            out.write(content.getBytes(StandardCharsets.UTF_8));
        }
        if (!tmp.renameTo(target)) {
            try (OutputStream out = new FileOutputStream(target)) {
                out.write(content.getBytes(StandardCharsets.UTF_8));
            }
            tmp.delete();
        }
    }

    private void persistSportMeta() {
        if (sportState == SPORT_IDLE && sportPoints.isEmpty()) {
            return;
        }
        String content = buildSportMeta(sportState, sportElapsedMs(),
                sportSessionStartWallMs, sportTotalMeters,
                sportAscentMeters, sportDescentMeters,
                sportSmoothedAltitude, sportLastAltitudeForGain,
                sportSegmentId, sportNeedSegmentBreak,
                sportAltitudeUseMsl, sportExported, sportPoints.size());
        try {
            writeFileAtomic(sportMetaFile(), content);
        } catch (Exception e) {
            return;
        }
        sportLastPersistMs = SystemClock.elapsedRealtime();
    }

    private String sportPointLine(Location loc, double alt,
                                  double cumDist, int segment,
                                  double smoothedAlt) {
        return String.format(Locale.US,
                "%d,%.7f,%.7f,%s,%s,%.1f,%d,%s\n",
                loc.getTime(), loc.getLatitude(), loc.getLongitude(),
                Double.isNaN(alt) ? "" : String.format(Locale.US, "%.2f", alt),
                loc.hasSpeed()
                        ? String.format(Locale.US, "%.2f", loc.getSpeed()) : "",
                cumDist, segment,
                Double.isNaN(smoothedAlt) ? ""
                        : String.format(Locale.US, "%.2f", smoothedAlt));
    }

    private void appendSportPointToFile(Location loc, double alt,
                                        double cumDist, int segment,
                                        double smoothedAlt) {
        String line = sportPointLine(loc, alt, cumDist, segment,
                smoothedAlt);
        try (OutputStream out = new FileOutputStream(sportPointsFile(), true)) {
            out.write(line.getBytes(StandardCharsets.UTF_8));
        } catch (Exception ignored) {
        }
    }

    private void clearSportFiles() {
        sportMetaFile().delete();
        sportPointsFile().delete();
    }

    // ---------- Sport history (auto-saved finished records) ----------
    //
    // Every finished recording is archived to
    // files/sport_history/<startWallMs>.meta + .csv (same formats as
    // the live session files) so records accumulate until the user
    // exports them in batch and deletes them manually. Exporting
    // never deletes; starting a new recording never touches history.

    private static class SportRecord {
        long id; // session start wall ms
        long elapsedMs;
        double totalMeters;
        boolean exported;
        int pointCount;
        List<String> metaLines;
    }

    private File sportHistoryDir() {
        return new File(sportStorageDir(), "sport_history");
    }

    private File sportHistoryMetaFile(long id) {
        return new File(sportHistoryDir(), id + ".meta");
    }

    private File sportHistoryPointsFile(long id) {
        return new File(sportHistoryDir(), id + ".csv");
    }

    // archiveCurrentSportSession() outcomes. EMPTY and FAILED must
    // stay distinct: EMPTY means nothing to lose, FAILED means
    // points exist but are not in history yet, so callers must not
    // claim "saved" or discard the session.
    private static final int ARCHIVE_EMPTY = 0;
    private static final int ARCHIVE_SAVED = 1;
    private static final int ARCHIVE_FAILED = 2;

    /**
     * Archive the current session into history. Idempotent for the
     * same session id (overwrite), preserves an already-exported
     * marker. Returns ARCHIVE_EMPTY when there is nothing worth
     * saving (no points), ARCHIVE_SAVED when the record is in
     * history, ARCHIVE_FAILED when points exist but writing failed
     * (session data is left untouched so a retry can succeed).
     */
    private int archiveCurrentSportSession() {
        if (sportPoints.isEmpty()) {
            return ARCHIVE_EMPTY;
        }
        if (sportSessionStartWallMs <= 0) {
            return ARCHIVE_FAILED; // points but no id to file under
        }
        long id = sportSessionStartWallMs;
        if (id == sportArchivedId) {
            return ARCHIVE_SAVED; // already saved into history
        }
        boolean exported = sportExported;
        SportRecord existing = loadSportRecord(id);
        if (existing != null && existing.exported) {
            exported = true;
        }
        StringBuilder points = new StringBuilder();
        for (int i = 0; i < sportPoints.size(); i++) {
            points.append(sportPointLine(sportPoints.get(i),
                    sportPointAltitudes.get(i),
                    sportPointDistances.get(i),
                    sportPointSegments.get(i),
                    sportPointSmoothedAltitudes.get(i)));
        }
        String meta = buildSportMeta(SPORT_FINISHED, sportElapsedMs(),
                id, sportTotalMeters, sportAscentMeters,
                sportDescentMeters, sportSmoothedAltitude,
                sportLastAltitudeForGain, sportSegmentId, false,
                sportAltitudeUseMsl, exported, sportPoints.size());
        try {
            // Points first, meta last: a meta without points is
            // skipped on load, points without meta are ignored.
            writeFileAtomic(sportHistoryPointsFile(id),
                    points.toString());
            writeFileAtomic(sportHistoryMetaFile(id), meta);
            sportArchivedId = id;
            return ARCHIVE_SAVED;
        } catch (Exception e) {
            return ARCHIVE_FAILED;
        }
    }

    private List<String> readLines(File file) throws Exception {
        List<String> lines = new ArrayList<>();
        try (BufferedReader reader = new BufferedReader(
                new InputStreamReader(new FileInputStream(file),
                        StandardCharsets.UTF_8))) {
            String line;
            while ((line = reader.readLine()) != null) {
                lines.add(line.trim());
            }
        }
        return lines;
    }

    private SportRecord parseSportRecord(long id, List<String> lines) {
        if (lines.size() < 14 || !"v1".equals(lines.get(0))) {
            return null;
        }
        SportRecord record = new SportRecord();
        record.id = id;
        record.elapsedMs = Long.parseLong(lines.get(2));
        record.totalMeters = Double.parseDouble(lines.get(4));
        record.exported = "1".equals(lines.get(12));
        record.pointCount = Integer.parseInt(lines.get(13));
        record.metaLines = lines;
        return record;
    }

    private SportRecord loadSportRecord(long id) {
        try {
            File meta = sportHistoryMetaFile(id);
            if (!meta.exists()) {
                return null;
            }
            return parseSportRecord(id, readLines(meta));
        } catch (Exception e) {
            return null;
        }
    }

    /** All saved records, newest first; corrupt entries skipped. */
    private List<SportRecord> loadSportHistory() {
        List<SportRecord> records = new ArrayList<>();
        File[] files = sportHistoryDir().listFiles();
        if (files == null) {
            return records;
        }
        for (File file : files) {
            String name = file.getName();
            if (!name.endsWith(".meta")) {
                continue;
            }
            try {
                long id = Long.parseLong(
                        name.substring(0, name.length() - 5));
                SportRecord record = parseSportRecord(id,
                        readLines(file));
                if (record != null && record.pointCount > 0) {
                    records.add(record);
                }
            } catch (Exception ignored) {
                // Corrupt history entry: skip, never crash.
            }
        }
        records.sort((a, b) -> Long.compare(b.id, a.id));
        return records;
    }

    private void markSportRecordExported(SportRecord record) {
        if (record.exported) {
            return;
        }
        record.exported = true;
        if (record.metaLines != null && record.metaLines.size() >= 14) {
            record.metaLines.set(12, "1");
            StringBuilder sb = new StringBuilder();
            for (String line : record.metaLines) {
                sb.append(line).append('\n');
            }
            try {
                writeFileAtomic(sportHistoryMetaFile(record.id),
                        sb.toString());
            } catch (Exception ignored) {
            }
        }
    }

    private String sportRecordLabel(SportRecord record) {
        String when = new SimpleDateFormat("yyyy-MM-dd HH:mm",
                Locale.US).format(new Date(record.id));
        long totalSec = record.elapsedMs / 1000;
        return when + " ・ " + String.format(Locale.US, "%.2f km",
                record.totalMeters / 1000.0)
                + " ・ " + String.format(Locale.US, "%02d:%02d:%02d",
                        totalSec / 3600, (totalSec % 3600) / 60,
                        totalSec % 60)
                + " ・ " + record.pointCount + " 點"
                + (record.exported ? " ・ 已導出" : "");
    }

    private Button sportHistoryButton(String text) {
        Button button = new Button(this);
        button.setText(text);
        button.setAllCaps(false);
        button.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14);
        button.setTextColor(getColor(R.color.md_on_primary));
        button.setBackgroundResource(R.drawable.bg_button_primary);
        button.setStateListAnimator(null);
        button.setMinHeight(dp(48));
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f);
        params.setMarginEnd(dp(8));
        button.setLayoutParams(params);
        return button;
    }

    private void renderSportHistory() {
        if (sportHistoryRows == null) {
            return;
        }
        List<SportRecord> records = loadSportHistory();
        sportHistoryRows.removeAllViews();
        boolean hasRecords = !records.isEmpty();
        if (sportExportAllGpxButton != null) {
            sportExportAllGpxButton.setEnabled(hasRecords);
            sportExportAllCsvButton.setEnabled(hasRecords);
        }
        if (!hasRecords) {
            TextView empty = new TextView(this);
            empty.setText("未有已保存記錄。完成一次記錄之後會自動保存喺呢度。");
            empty.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14);
            empty.setTextColor(
                    getColor(R.color.md_on_surface_variant));
            LinearLayout.LayoutParams params =
                    new LinearLayout.LayoutParams(
                            LinearLayout.LayoutParams.MATCH_PARENT,
                            LinearLayout.LayoutParams.WRAP_CONTENT);
            params.topMargin = dp(12);
            empty.setLayoutParams(params);
            sportHistoryRows.addView(empty);
            return;
        }
        for (SportRecord record : records) {
            TextView label = new TextView(this);
            label.setText(sportRecordLabel(record));
            label.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
            label.setTextColor(getColor(R.color.md_on_surface));
            label.setBackgroundResource(R.drawable.bg_device);
            int pad = dp(14);
            label.setPadding(pad, pad, pad, pad);
            LinearLayout.LayoutParams labelParams =
                    new LinearLayout.LayoutParams(
                            LinearLayout.LayoutParams.MATCH_PARENT,
                            LinearLayout.LayoutParams.WRAP_CONTENT);
            labelParams.topMargin = dp(12);
            label.setLayoutParams(labelParams);
            // Tap the record itself: open the route on the
            // built-in OSM map. Export/delete stay on their own
            // buttons below.
            label.setClickable(true);
            label.setOnClickListener(
                    v -> openSportRecordRoute(record));
            sportHistoryRows.addView(label);

            LinearLayout row = new LinearLayout(this);
            row.setOrientation(LinearLayout.HORIZONTAL);
            LinearLayout.LayoutParams rowParams =
                    new LinearLayout.LayoutParams(
                            LinearLayout.LayoutParams.MATCH_PARENT,
                            LinearLayout.LayoutParams.WRAP_CONTENT);
            rowParams.topMargin = dp(8);
            row.setLayoutParams(rowParams);
            Button gpx = sportHistoryButton("導出 GPX");
            Button csv = sportHistoryButton("導出 CSV");
            Button delete = sportHistoryButton("刪除");
            gpx.setOnClickListener(
                    v -> exportSportRecord(record, true, true));
            csv.setOnClickListener(
                    v -> exportSportRecord(record, false, true));
            delete.setOnClickListener(
                    v -> confirmDeleteSportRecord(record));
            row.addView(gpx);
            row.addView(csv);
            row.addView(delete);
            sportHistoryRows.addView(row);
        }
    }

    private void confirmDeleteSportRecord(SportRecord record) {
        new AlertDialog.Builder(this)
                .setTitle("刪除呢段記錄？")
                .setMessage(sportRecordLabel(record)
                        + "\n刪除之後冇得復原"
                        + (record.exported ? "。" : "（未導出）。"))
                .setNegativeButton("取消", null)
                .setPositiveButton("刪除", (dialog, which) -> {
                    sportHistoryMetaFile(record.id).delete();
                    sportHistoryPointsFile(record.id).delete();
                    if (record.id == sportSessionStartWallMs
                            && sportState == SPORT_FINISHED) {
                        // This record IS the current session: clear
                        // the session files and in-memory state too,
                        // otherwise relaunch would restore the
                        // FINISHED session and re-archive it,
                        // resurrecting the deleted record. (An
                        // in-memory flag alone does not survive
                        // process death, and onDestroy would
                        // re-persist the FINISHED meta.)
                        resetSportData();
                        sportState = SPORT_IDLE;
                        clearSportFiles();
                    }
                    sportStatusOverride = "已刪除一段已保存記錄。";
                    renderSport();
                    renderSportHistory();
                })
                .show();
    }

    /** Load a saved record's points for export; null on failure. */
    private SportPointData loadSportRecordPoints(SportRecord record) {
        SportPointData data = new SportPointData();
        try {
            for (String line : readLines(
                    sportHistoryPointsFile(record.id))) {
                if (data.points.size() >= record.pointCount) {
                    break;
                }
                String[] f = line.split(",", -1);
                if (f.length < 8) {
                    continue;
                }
                Location loc = new Location(
                        LocationManager.GPS_PROVIDER);
                loc.setTime(Long.parseLong(f[0]));
                loc.setLatitude(Double.parseDouble(f[1]));
                loc.setLongitude(Double.parseDouble(f[2]));
                double alt = f[3].isEmpty() ? Double.NaN
                        : Double.parseDouble(f[3]);
                if (!Double.isNaN(alt)) {
                    loc.setAltitude(alt);
                }
                if (!f[4].isEmpty()) {
                    loc.setSpeed(Float.parseFloat(f[4]));
                }
                data.points.add(loc);
                data.altitudes.add(alt);
                data.distances.add(Double.parseDouble(f[5]));
                data.segments.add(Integer.parseInt(f[6]));
            }
        } catch (Exception e) {
            return null;
        }
        return data.points.isEmpty() ? null : data;
    }

    private static class SportPointData {
        final List<Location> points = new ArrayList<>();
        final List<Double> distances = new ArrayList<>();
        final List<Integer> segments = new ArrayList<>();
        final List<Double> altitudes = new ArrayList<>();
    }

    /** Restore a persisted session, if any. Called once from onCreate. */
    private void restoreSportSession() {
        File meta = sportMetaFile();
        if (!meta.exists()) {
            return;
        }
        try {
            List<String> lines = new ArrayList<>();
            try (BufferedReader reader = new BufferedReader(
                    new InputStreamReader(new FileInputStream(meta),
                            StandardCharsets.UTF_8))) {
                String line;
                while ((line = reader.readLine()) != null) {
                    lines.add(line.trim());
                }
            }
            if (lines.size() < 14 || !"v1".equals(lines.get(0))) {
                return;
            }
            int state = Integer.parseInt(lines.get(1));
            long elapsedAtSave = Long.parseLong(lines.get(2));
            sportSessionStartWallMs = Long.parseLong(lines.get(3));
            sportTotalMeters = Double.parseDouble(lines.get(4));
            sportAscentMeters = Double.parseDouble(lines.get(5));
            sportDescentMeters = Double.parseDouble(lines.get(6));
            sportSmoothedAltitude = Double.parseDouble(lines.get(7));
            sportLastAltitudeForGain = Double.parseDouble(lines.get(8));
            sportSegmentId = Integer.parseInt(lines.get(9));
            sportNeedSegmentBreak = "1".equals(lines.get(10));
            int msl = Integer.parseInt(lines.get(11));
            sportAltitudeUseMsl = msl < 0 ? null : msl == 1;
            sportExported = "1".equals(lines.get(12));
            int metaPointCount = Integer.parseInt(lines.get(13));

            File pointsFile = sportPointsFile();
            if (pointsFile.exists()) {
                try (BufferedReader reader = new BufferedReader(
                        new InputStreamReader(new FileInputStream(pointsFile),
                                StandardCharsets.UTF_8))) {
                    String line;
                    while ((line = reader.readLine()) != null
                            && sportPoints.size() < metaPointCount) {
                        String[] f = line.split(",", -1);
                        if (f.length < 8) {
                            continue;
                        }
                        Location loc = new Location(
                                LocationManager.GPS_PROVIDER);
                        loc.setTime(Long.parseLong(f[0]));
                        loc.setLatitude(Double.parseDouble(f[1]));
                        loc.setLongitude(Double.parseDouble(f[2]));
                        double alt = f[3].isEmpty() ? Double.NaN
                                : Double.parseDouble(f[3]);
                        if (!Double.isNaN(alt)) {
                            loc.setAltitude(alt);
                        }
                        if (!f[4].isEmpty()) {
                            loc.setSpeed(Float.parseFloat(f[4]));
                        }
                        sportPoints.add(loc);
                        sportPointAltitudes.add(alt);
                        sportPointDistances.add(Double.parseDouble(f[5]));
                        sportPointSegments.add(Integer.parseInt(f[6]));
                        sportPointSmoothedAltitudes.add(f[7].isEmpty()
                                ? Double.NaN : Double.parseDouble(f[7]));
                    }
                }
            }
            if (!sportPointDistances.isEmpty()) {
                sportTotalMeters = sportPointDistances.get(
                        sportPointDistances.size() - 1);
            }
            // Freeze elapsed at the last save; time while the process
            // was dead is not counted as exercise time.
            sportElapsedBaseMs = elapsedAtSave;
            sportSegmentStartMs = SystemClock.elapsedRealtime();
            if (state == SPORT_RECORDING) {
                // Process died mid-recording: resume automatically if
                // we still have permission, else park as paused.
                sportNeedSegmentBreak = true;
                if (hasLocationPermission()) {
                    sportState = SPORT_RECORDING;
                    sportStatusOverride = "已恢復記錄（中斷期間冇記錄，"
                            + "新一段重新開始計）。";
                    startSportUpdates();
                } else {
                    sportState = SPORT_PAUSED;
                    sportStatusOverride = "已恢復記錄，但定位權限冇咗，"
                            + "俾返權限再撳繼續。";
                }
            } else if (state == SPORT_PAUSED || state == SPORT_FINISHED) {
                sportState = state;
                if (state == SPORT_PAUSED) {
                    sportStatusOverride = "已恢復未完成嘅記錄，撳繼續或者完成。";
                } else {
                    // Finished before history existed (or crash before
                    // archiving): save it into history now so it is
                    // not lost when a new recording starts. Only
                    // claim "saved" when the archive really landed;
                    // on failure the session files stay put (the
                    // persistSportMeta below) so it can be retried.
                    int archived = archiveCurrentSportSession();
                    if (archived == ARCHIVE_SAVED) {
                        sportStatusOverride = "已恢復完成嘅記錄，已保存喺已保存記錄，可以之後一次過導出。";
                    } else if (archived == ARCHIVE_EMPTY) {
                        sportStatusOverride = "已恢復完成嘅記錄（冇記錄點，冇保存）。";
                    } else {
                        sportStatusOverride = "已恢復完成嘅記錄，但保存去已保存記錄失敗（寫檔出錯）。可以先導出 GPX / CSV 備份，唔好開始新記錄住。";
                    }
                }
            } else {
                sportState = SPORT_IDLE;
            }
            persistSportMeta();
        } catch (Exception e) {
            // Corrupt session file: start clean rather than crash.
            resetSportData();
            sportState = SPORT_IDLE;
            clearSportFiles();
        }
    }

    private void onSportStartPause() {
        if (sportState == SPORT_IDLE || sportState == SPORT_FINISHED) {
            // Finished records are auto-saved into history, so
            // starting a new recording loses nothing: no
            // confirmation needed.
            requestSportStart();
        } else if (sportState == SPORT_RECORDING) {
            pauseSport();
        } else if (sportState == SPORT_PAUSED) {
            requestSportResume();
        }
    }

    /** Notification pause/resume: only valid while recording/paused. */
    private void onSportNotificationPauseResume() {
        if (sportState == SPORT_RECORDING) {
            pauseSport();
        } else if (sportState == SPORT_PAUSED) {
            requestSportResume();
        }
        // IDLE/FINISHED: stale notification action, ignore so a late
        // tap can never wipe a finished, unexported session.
    }

    private void requestSportStart() {
        if (!hasLocationPermission()) {
            // Stay in the current state (previous data intact) until
            // permission is actually granted.
            sportPendingStart = true;
            sportPendingResume = false;
            sportStatusOverride = "要俾「精確位置」權限先記錄到。";
            renderSport();
            requestPermissions(new String[]{
                    Manifest.permission.ACCESS_FINE_LOCATION,
                    Manifest.permission.ACCESS_COARSE_LOCATION},
                    REQ_LOCATION);
            return;
        }
        beginSportRecording();
    }

    private void requestSportResume() {
        if (!hasLocationPermission()) {
            sportPendingResume = true;
            sportPendingStart = false;
            sportStatusOverride = "定位權限冇咗，俾返「精確位置」先繼續到。";
            renderSport();
            requestPermissions(new String[]{
                    Manifest.permission.ACCESS_FINE_LOCATION,
                    Manifest.permission.ACCESS_COARSE_LOCATION},
                    REQ_LOCATION);
            return;
        }
        resumeSport();
    }

    /** Permission result hook for sport (called for REQ_LOCATION). */
    private void onSportPermissionResult() {
        if (sportPendingStart) {
            sportPendingStart = false;
            if (hasLocationPermission()) {
                beginSportRecording();
            } else {
                sportStatusOverride = "未俾精確位置權限，冇開始記錄。"
                        + "撳開始可以再試。";
                renderSport();
            }
        } else if (sportPendingResume) {
            sportPendingResume = false;
            if (hasLocationPermission()
                    && sportState == SPORT_PAUSED) {
                resumeSport();
            } else if (sportState == SPORT_PAUSED) {
                sportStatusOverride = "未俾精確位置權限，記錄維持暫停。"
                        + "撳繼續可以再試。";
                renderSport();
            }
        }
    }

    private void beginSportRecording() {
        // Safety net: never discard points that were not archived
        // (e.g. finished session restored from an older version).
        // If archiving failed, abort instead of clearing the only
        // copy; pressing start again retries the archive.
        if (archiveCurrentSportSession() == ARCHIVE_FAILED) {
            sportStatusOverride = "之前段記錄保存失敗（寫檔出錯），為免唔見咗，冇開始新記錄。可以先導出 GPX / CSV 備份，搞掂儲存空間再撳開始。";
            renderSport();
            return;
        }
        resetSportData();
        clearSportFiles();
        sportState = SPORT_RECORDING;
        sportSegmentId = 1;
        sportNeedSegmentBreak = false;
        sportSessionStartWallMs = System.currentTimeMillis();
        sportSegmentStartMs = SystemClock.elapsedRealtime();
        sportStatusOverride = null;
        startSportUpdates();
        persistSportMeta();
        renderSport();
    }

    private void pauseSport() {
        sportElapsedBaseMs += SystemClock.elapsedRealtime()
                - sportSegmentStartMs;
        sportState = SPORT_PAUSED;
        sportNeedSegmentBreak = true;
        sportStatusOverride = null;
        stopSportUpdates(false);
        persistSportMeta();
        renderSport();
    }

    private void resumeSport() {
        sportState = SPORT_RECORDING;
        sportSegmentStartMs = SystemClock.elapsedRealtime();
        sportNeedSegmentBreak = true;
        sportStatusOverride = null;
        startSportUpdates();
        persistSportMeta();
        renderSport();
    }

    private void resetSportData() {
        sportPoints.clear();
        sportPointDistances.clear();
        sportPointSegments.clear();
        sportPointAltitudes.clear();
        sportPointSmoothedAltitudes.clear();
        sportTotalMeters = 0;
        sportElapsedBaseMs = 0;
        sportSmoothedAltitude = Double.NaN;
        sportAscentMeters = 0;
        sportDescentMeters = 0;
        sportLastAltitudeForGain = Double.NaN;
        sportSegmentId = 1;
        sportNeedSegmentBreak = false;
        sportAltitudeUseMsl = null;
        sportExported = false;
        sportSessionStartWallMs = 0;
        sportArchivedId = 0;
    }

    private void startSportUpdates() {
        if (locationManager == null) {
            locationManager = getSystemService(LocationManager.class);
        }
        if (locationManager == null || !hasLocationPermission()) {
            return;
        }
        try {
            locationManager.requestLocationUpdates(
                    LocationManager.GPS_PROVIDER, 1000, 1,
                    sportListener, Looper.getMainLooper());
            if (!locationManager.isProviderEnabled(
                    LocationManager.GPS_PROVIDER)) {
                sportStatusOverride = "GPS 未開啟，記錄暫停更新，"
                        + "開返定位會自動繼續。";
            }
        } catch (SecurityException | IllegalArgumentException e) {
            sportStatusOverride = "開唔到 GPS：" + e.getMessage();
        }
        if (Build.VERSION.SDK_INT >= 33 && checkSelfPermission(
                Manifest.permission.POST_NOTIFICATIONS)
                != PackageManager.PERMISSION_GRANTED) {
            requestPermissions(new String[]{
                    Manifest.permission.POST_NOTIFICATIONS}, 1003);
        }
        SportService.start(this, sportNotificationText());
        sportLastNotificationMs = SystemClock.elapsedRealtime();
        mainHandler.removeCallbacks(sportTickRunnable);
        mainHandler.postDelayed(sportTickRunnable, 1000);
    }

    private void stopSportUpdates(boolean stopService) {
        if (locationManager != null) {
            try {
                locationManager.removeUpdates(sportListener);
            } catch (Exception ignored) {
            }
        }
        if (stopService) {
            SportService.stop(this);
        } else {
            SportService.updateText(this,
                    sportNotificationText(), true);
            sportLastNotificationMs = SystemClock.elapsedRealtime();
        }
        mainHandler.removeCallbacks(sportTickRunnable);
    }

    private void finishSport() {
        if (sportState != SPORT_RECORDING
                && sportState != SPORT_PAUSED) {
            return; // stale notification tap / double finish
        }
        if (sportState == SPORT_RECORDING) {
            sportElapsedBaseMs += SystemClock.elapsedRealtime()
                    - sportSegmentStartMs;
        }
        sportState = SPORT_FINISHED;
        stopSportUpdates(true);
        persistSportMeta();
        int archived = archiveCurrentSportSession();
        if (archived == ARCHIVE_SAVED) {
            sportStatusOverride = "完成，已自動保存去已保存記錄，可以之後一次過導出。";
        } else if (archived == ARCHIVE_EMPTY) {
            sportStatusOverride = "完成（冇記錄點，冇保存）。";
        } else {
            sportStatusOverride = "完成，但保存去已保存記錄失敗（寫檔出錯）。記錄仲喺度，可以先導出 GPX / CSV 備份，或者撳開始新記錄再試保存。";
        }
        renderSport();
        renderSportHistory();
    }

    private long sportElapsedMs() {
        long ms = sportElapsedBaseMs;
        if (sportState == SPORT_RECORDING) {
            ms += SystemClock.elapsedRealtime() - sportSegmentStartMs;
        }
        return ms;
    }

    /**
     * Altitude from one consistent source for the whole session: the
     * first altitude-bearing point decides MSL (Android 14+, when
     * available) vs ellipsoidal, so the series never jumps between
     * the two datums mid-recording.
     */
    private double sportAltitudeOf(Location loc) {
        boolean hasMsl = Build.VERSION.SDK_INT >= 34
                && loc.hasMslAltitude();
        if (sportAltitudeUseMsl == null) {
            if (hasMsl) {
                sportAltitudeUseMsl = true;
            } else if (loc.hasAltitude()) {
                sportAltitudeUseMsl = false;
            } else {
                return Double.NaN;
            }
        }
        if (sportAltitudeUseMsl) {
            return hasMsl ? loc.getMslAltitudeMeters() : Double.NaN;
        }
        return loc.hasAltitude() ? loc.getAltitude() : Double.NaN;
    }

    private void addSportPoint(Location loc) {
        if (loc.hasAccuracy() && loc.getAccuracy() > 30) {
            return;
        }
        boolean segmentBreak = sportNeedSegmentBreak
                || sportPoints.isEmpty();
        if (!sportPoints.isEmpty() && !segmentBreak) {
            Location last = sportPoints.get(sportPoints.size() - 1);
            float dist = last.distanceTo(loc);
            long dt = loc.getTime() - last.getTime();
            if (dt <= 0) {
                return; // out-of-order / duplicate timestamp
            }
            if (dt > 30000) {
                // Long GPS gap (tunnel, signal loss): start a new
                // segment instead of counting the straight-line jump.
                segmentBreak = true;
            } else {
                double impliedSpeed = dist / (dt / 1000.0); // m/s
                if (impliedSpeed > 60) {
                    return; // teleport / bad fix
                }
                // Stationary drift filter: standing still, GPS wander
                // of a few metres must not accumulate distance. Slow
                // walking reports speed well above 0.3 m/s and moves
                // further than the drift radius, so it is kept.
                if (loc.hasSpeed() && loc.getSpeed() < 0.3f
                        && dist < 8) {
                    return;
                }
                if (dist < 2 && dt < 5000) {
                    return;
                }
                if (!loc.hasSpeed() && dist < 3 && dt < 10000
                        && impliedSpeed < 0.3) {
                    return;
                }
                sportTotalMeters += dist;
            }
        }
        if (segmentBreak && !sportPoints.isEmpty()) {
            sportSegmentId++;
            // Altitude gain tracking restarts per segment so a jump
            // between segments is not counted as climb/descent.
            sportLastAltitudeForGain = Double.NaN;
        }
        sportNeedSegmentBreak = false;
        double alt = sportAltitudeOf(loc);
        if (!Double.isNaN(alt)) {
            sportSmoothedAltitude = Double.isNaN(sportSmoothedAltitude)
                    ? alt : sportSmoothedAltitude * 0.7 + alt * 0.3;
            if (Double.isNaN(sportLastAltitudeForGain)) {
                sportLastAltitudeForGain = sportSmoothedAltitude;
            } else {
                double diff = sportSmoothedAltitude
                        - sportLastAltitudeForGain;
                if (diff >= 3) {
                    sportAscentMeters += diff;
                    sportLastAltitudeForGain = sportSmoothedAltitude;
                } else if (diff <= -3) {
                    sportDescentMeters += -diff;
                    sportLastAltitudeForGain = sportSmoothedAltitude;
                }
            }
        }
        // New data after an export means the session as a whole is
        // no longer fully exported (start-over must confirm again).
        sportExported = false;
        sportPoints.add(loc);
        sportPointDistances.add(sportTotalMeters);
        sportPointSegments.add(sportSegmentId);
        sportPointAltitudes.add(alt);
        sportPointSmoothedAltitudes.add(sportSmoothedAltitude);
        appendSportPointToFile(loc, alt, sportTotalMeters,
                sportSegmentId, sportSmoothedAltitude);
        persistSportMeta();
        if (currentScreen == SCREEN_SPORT) {
            renderSport();
        }
    }

    private double sportGradientPercent() {
        int n = sportPoints.size();
        if (n < 2 || sportTotalMeters < 20) {
            return Double.NaN;
        }
        int currentSegment = sportPointSegments.get(n - 1);
        double targetDist = sportTotalMeters - 50;
        int i = n - 1;
        while (i > 0 && sportPointDistances.get(i) > targetDist
                && sportPointSegments.get(i - 1) == currentSegment) {
            i--;
        }
        if (sportPointSegments.get(i) != currentSegment) {
            return Double.NaN;
        }
        double runDist = sportTotalMeters - sportPointDistances.get(i);
        // Smoothed altitudes, matching the displayed altitude, so the
        // gradient does not swing with raw GPS altitude noise.
        double altNow = sportPointSmoothedAltitudes.get(n - 1);
        double altThen = sportPointSmoothedAltitudes.get(i);
        if (runDist < 20 || Double.isNaN(altNow) || Double.isNaN(altThen)) {
            return Double.NaN;
        }
        return (altNow - altThen) / runDist * 100.0;
    }

    private double sportCurrentSpeedKmh() {
        if (sportPoints.isEmpty()) {
            return 0;
        }
        Location last = sportPoints.get(sportPoints.size() - 1);
        // No fresh fix for a while (tunnel, stationary filtering):
        // speed decays to 0 instead of freezing at the last value.
        if (System.currentTimeMillis() - last.getTime() > 5000) {
            return 0;
        }
        if (last.hasSpeed()) {
            return last.getSpeed() * 3.6;
        }
        if (sportPoints.size() >= 2) {
            int n = sportPoints.size();
            if (!sportPointSegments.get(n - 1)
                    .equals(sportPointSegments.get(n - 2))) {
                return 0;
            }
            Location prev = sportPoints.get(n - 2);
            long dt = last.getTime() - prev.getTime();
            if (dt > 0) {
                return prev.distanceTo(last) / (dt / 1000.0) * 3.6;
            }
        }
        return 0;
    }

    private String paceText(double kmh) {
        if (kmh < 0.5) {
            return "--";
        }
        long totalSec = Math.round(3600.0 / kmh);
        return String.format(Locale.US, "%d'%02d\" /km",
                totalSec / 60, totalSec % 60);
    }

    private void renderSport() {
        sportDistance.setText(String.format(Locale.US,
                "%.2f km", sportTotalMeters / 1000.0));
        long elapsed = sportElapsedMs();
        double avgKmh = elapsed > 0
                ? sportTotalMeters / (elapsed / 1000.0) * 3.6 : 0;
        double curKmh = sportState == SPORT_RECORDING
                ? sportCurrentSpeedKmh() : 0;
        double gradient = sportGradientPercent();
        sportRows.removeAllViews();
        long totalSec = elapsed / 1000;
        addInfoRow(sportRows, "時間", String.format(Locale.US,
                "%02d:%02d:%02d", totalSec / 3600,
                (totalSec % 3600) / 60, totalSec % 60));
        addInfoRow(sportRows, "配速（即時 / 平均）",
                paceText(curKmh) + " / " + paceText(avgKmh));
        addInfoRow(sportRows, "時速", String.format(Locale.US,
                "%.1f km/h", curKmh));
        addInfoRow(sportRows, "海拔", Double.isNaN(sportSmoothedAltitude)
                ? "未有（等 GPS 鎖定）"
                : String.format(Locale.US, "%.0f 米", sportSmoothedAltitude));
        addInfoRow(sportRows, "坡度", Double.isNaN(gradient)
                ? "--（行多陣先計到）"
                : String.format(Locale.US, "%+.1f%%", gradient));
        addInfoRow(sportRows, "累計爬升 / 下降", String.format(Locale.US,
                "%.0f 米 / %.0f 米", sportAscentMeters, sportDescentMeters));
        addInfoRow(sportRows, "記錄點", sportPoints.size() + " 個");
        switch (sportState) {
            case SPORT_RECORDING:
                sportStartButton.setText("暫停");
                break;
            case SPORT_PAUSED:
                sportStartButton.setText("繼續");
                break;
            case SPORT_FINISHED:
                sportStartButton.setText("開始新記錄");
                break;
            default:
                sportStartButton.setText("開始");
                break;
        }
        // A status override (GPS off, permission denied, restored,
        // exported...) wins over the default state text so the
        // per-second tick render cannot overwrite it.
        if (sportStatusOverride != null) {
            sportStatus.setText(sportStatusOverride);
        } else {
            switch (sportState) {
                case SPORT_RECORDING:
                    sportStatus.setText(sportPoints.isEmpty()
                            ? "搜尋衛星中…去室外鎖定後開始計里程。"
                            : "記錄中");
                    break;
                case SPORT_PAUSED:
                    sportStatus.setText("已暫停");
                    break;
                case SPORT_FINISHED:
                    sportStatus.setText("完成，可以導出 GPX / CSV。");
                    break;
                default:
                    sportStatus.setText("撳開始記錄，室外 GPS 鎖定後數據最準。記錄中可以鎖屏。");
                    break;
            }
        }
        boolean hasData = !sportPoints.isEmpty();
        sportFinishButton.setEnabled(
                sportState == SPORT_RECORDING || sportState == SPORT_PAUSED);
        sportExportGpxButton.setEnabled(hasData
                && sportState != SPORT_RECORDING);
        sportExportCsvButton.setEnabled(hasData
                && sportState != SPORT_RECORDING);
        if (sportState == SPORT_RECORDING) {
            long now = SystemClock.elapsedRealtime();
            // Throttle notification rebuilds to every 5 seconds
            // (state changes update immediately elsewhere); also keep
            // the persisted elapsed reasonably fresh.
            if (now - sportLastNotificationMs >= 5000) {
                SportService.updateText(this, sportNotificationText());
                sportLastNotificationMs = now;
            }
            if (now - sportLastPersistMs >= 5000) {
                persistSportMeta();
            }
        }
    }

    private String sportNotificationText() {
        long totalSec = sportElapsedMs() / 1000;
        return String.format(Locale.US, "%.2f km ・ %02d:%02d:%02d",
                sportTotalMeters / 1000.0, totalSec / 3600,
                (totalSec % 3600) / 60, totalSec % 60);
    }

    private String sportFileBaseName(long startWallMs) {
        long when = startWallMs > 0
                ? startWallMs : System.currentTimeMillis();
        return "sport-" + new SimpleDateFormat("yyyyMMdd-HHmmss",
                Locale.US).format(new Date(when));
    }

    /** Write an export file to Downloads/kk-tools; returns where. */
    private String writeSportExportFile(String name, String content,
                                        String mime) throws Exception {
        if (Build.VERSION.SDK_INT >= 29) {
            ContentValues values = new ContentValues();
            values.put(MediaStore.Downloads.DISPLAY_NAME, name);
            values.put(MediaStore.Downloads.MIME_TYPE, mime);
            values.put(MediaStore.Downloads.RELATIVE_PATH,
                    Environment.DIRECTORY_DOWNLOADS + "/kk-tools");
            Uri uri = getContentResolver().insert(
                    MediaStore.Downloads.EXTERNAL_CONTENT_URI, values);
            if (uri == null) {
                throw new IllegalStateException("insert failed");
            }
            try (OutputStream out =
                    getContentResolver().openOutputStream(uri)) {
                if (out == null) {
                    throw new IllegalStateException("open failed");
                }
                out.write(content.getBytes(StandardCharsets.UTF_8));
            }
            // MediaStore auto-renames on name collision.
            return "下載/kk-tools/" + name;
        }
        File dir = getExternalFilesDir(Environment.DIRECTORY_DOWNLOADS);
        if (dir == null) {
            throw new IllegalStateException("儲存空間不可用");
        }
        File file = new File(dir, name);
        int suffix = 2;
        while (file.exists()) {
            int dot = name.lastIndexOf('.');
            file = new File(dir, name.substring(0, dot) + "-"
                    + suffix + name.substring(dot));
            suffix++;
        }
        try (OutputStream out = new FileOutputStream(file)) {
            out.write(content.getBytes(StandardCharsets.UTF_8));
        }
        return file.getAbsolutePath();
    }

    private void exportSport(boolean gpx) {
        if (sportPoints.isEmpty()) {
            return;
        }
        String name = sportFileBaseName(sportSessionStartWallMs)
                + (gpx ? ".gpx" : ".csv");
        String content = gpx
                ? buildGpx(sportPoints, sportPointSegments,
                        sportPointAltitudes)
                : buildCsv(sportPoints, sportPointDistances,
                        sportPointSegments, sportPointAltitudes);
        try {
            String where = writeSportExportFile(name, content,
                    gpx ? "application/gpx+xml" : "text/csv");
            sportExported = true;
            persistSportMeta();
            SportRecord record = loadSportRecord(
                    sportSessionStartWallMs);
            if (record != null) {
                markSportRecordExported(record);
            }
            sportStatusOverride = "已導出：" + where;
        } catch (Exception e) {
            sportStatusOverride = "導出失敗：" + e.getMessage();
        }
        renderSport();
        renderSportHistory();
    }

    /**
     * Export one saved record. Exporting never deletes the record;
     * the user deletes manually after exporting. Returns success.
     */
    private boolean exportSportRecord(SportRecord record, boolean gpx,
                                      boolean report) {
        SportPointData data = loadSportRecordPoints(record);
        if (data == null) {
            if (report) {
                sportStatusOverride = "讀唔到呢段記錄嘅數據，導出失敗。";
                renderSport();
            }
            return false;
        }
        String name = sportFileBaseName(record.id)
                + (gpx ? ".gpx" : ".csv");
        String content = gpx
                ? buildGpx(data.points, data.segments, data.altitudes)
                : buildCsv(data.points, data.distances, data.segments,
                        data.altitudes);
        try {
            String where = writeSportExportFile(name, content,
                    gpx ? "application/gpx+xml" : "text/csv");
            markSportRecordExported(record);
            if (record.id == sportSessionStartWallMs) {
                sportExported = true;
                persistSportMeta();
            }
            if (report) {
                sportStatusOverride = "已導出：" + where
                        + "（記錄保留，要刪自己撳刪除）";
                renderSport();
                renderSportHistory();
            }
            return true;
        } catch (Exception e) {
            if (report) {
                sportStatusOverride = "導出失敗：" + e.getMessage();
                renderSport();
            }
            return false;
        }
    }

    private void exportAllSportHistory(boolean gpx) {
        List<SportRecord> records = loadSportHistory();
        if (records.isEmpty()) {
            sportStatusOverride = "未有已保存記錄，冇嘢導出。";
            renderSport();
            return;
        }
        int ok = 0;
        for (SportRecord record : records) {
            if (exportSportRecord(record, gpx, false)) {
                ok++;
            }
        }
        sportStatusOverride = "已一次過導出 " + ok + "/"
                + records.size() + " 段記錄（"
                + (gpx ? "GPX" : "CSV")
                + "）去下載/kk-tools；記錄保留，導出完自己人手刪除。";
        renderSport();
        renderSportHistory();
    }

    /**
     * Tap a saved record: show its route on the built-in
     * OpenStreetMap map (WebView + self-contained slippy-map JS,
     * tiles from tile.openstreetmap.org). No external map app and
     * no GPX hand-off needed; the only network traffic is OSM tile
     * images. Coordinates are injected as a literal JSON array of
     * validated numbers; there is no JS bridge into the app.
     */
    private void openSportRecordRoute(SportRecord record) {
        SportPointData data = loadSportRecordPoints(record);
        if (data == null || data.points.isEmpty()) {
            sportStatusOverride = "讀唔到呢段記錄嘅數據，開唔到路線。";
            renderSport();
            return;
        }
        String segmentsJson = buildRouteSegmentsJson(data);
        if (segmentsJson == null) {
            sportStatusOverride = "呢段記錄冇有效座標，開唔到路線。";
            renderSport();
            return;
        }
        currentScreen = SCREEN_SPORT_MAP;
        hideAllScreens();
        sportMapLayout.setVisibility(View.VISIBLE);
        sportMapInfo.setText(sportRecordLabel(record)
                + "\n綠點係起點，紅點係終點；可以拖動同雙指縮放。");
        WebView webView = new WebView(this);
        sportMapWebView = webView;
        WebSettings settings = webView.getSettings();
        settings.setJavaScriptEnabled(true);
        settings.setDomStorageEnabled(false);
        settings.setAllowFileAccess(false);
        settings.setAllowContentAccess(false);
        settings.setMixedContentMode(
                WebSettings.MIXED_CONTENT_NEVER_ALLOW);
        settings.setUserAgentString(settings.getUserAgentString()
                + " kk-tools/1.27 (Android)");
        webView.setWebViewClient(new WebViewClient() {
            @Override
            public boolean shouldOverrideUrlLoading(
                    WebView view, WebResourceRequest request) {
                // The map page never navigates anywhere; tile
                // images are subresource loads, not navigations.
                return true;
            }
        });
        // Parent is a ScrollView: keep map drags/pinches for the map.
        webView.setOnTouchListener((v, event) -> {
            v.getParent().requestDisallowInterceptTouchEvent(true);
            return false;
        });
        sportMapContainer.removeAllViews();
        sportMapContainer.addView(webView,
                new FrameLayout.LayoutParams(
                        FrameLayout.LayoutParams.MATCH_PARENT,
                        FrameLayout.LayoutParams.MATCH_PARENT));
        webView.loadDataWithBaseURL("https://tile.openstreetmap.org/",
                buildSportMapHtml(segmentsJson), "text/html",
                "UTF-8", null);
    }

    private void destroySportMapWebView() {
        if (sportMapWebView != null) {
            sportMapContainer.removeView(sportMapWebView);
            sportMapWebView.stopLoading();
            sportMapWebView.destroy();
            sportMapWebView = null;
        }
    }

    /**
     * Route as JSON: array of segments, each an array of
     * [lat, lon] pairs. Only finite, in-range numbers are emitted,
     * so the literal is safe to embed in the page. Long routes are
     * decimated to ~2000 display points (segment endpoints kept).
     */
    private String buildRouteSegmentsJson(SportPointData data) {
        int total = data.points.size();
        int step = total > 2000 ? (total + 1999) / 2000 : 1;
        StringBuilder sb = new StringBuilder("[");
        boolean firstSegment = true;
        boolean anyPoint = false;
        int i = 0;
        while (i < total) {
            int segment = data.segments.get(i);
            StringBuilder seg = new StringBuilder("[");
            boolean firstPoint = true;
            int segStart = i;
            while (i < total && data.segments.get(i) == segment) {
                boolean keep = (i - segStart) % step == 0
                        || i + 1 >= total
                        || data.segments.get(i + 1) != segment;
                if (keep) {
                    Location loc = data.points.get(i);
                    double lat = loc.getLatitude();
                    double lon = loc.getLongitude();
                    if (Double.isFinite(lat) && Double.isFinite(lon)
                            && lat >= -90 && lat <= 90
                            && lon >= -180 && lon <= 180) {
                        if (!firstPoint) {
                            seg.append(',');
                        }
                        seg.append('[')
                                .append(String.format(Locale.US,
                                        "%.7f,%.7f", lat, lon))
                                .append(']');
                        firstPoint = false;
                        anyPoint = true;
                    }
                }
                i++;
            }
            if (!firstPoint) {
                if (!firstSegment) {
                    sb.append(',');
                }
                sb.append(seg).append(']');
                firstSegment = false;
            }
        }
        sb.append(']');
        return anyPoint ? sb.toString() : null;
    }

    /**
     * Self-contained slippy map: OSM raster tiles + canvas route
     * overlay, drag pan, pinch/buttons/wheel zoom, fit-to-route.
     * Web Mercator: normalized x=(lon+180)/360,
     * y=(1-ln(tan(lat)+sec(lat))/pi)/2; world pixel size at zoom z
     * is 256*2^z. Tiles use integer zoom round(z) scaled by
     * 2^(z-round(z)) so pinch zoom is smooth.
     */
    private String buildSportMapHtml(String segmentsJson) {
        return "<!DOCTYPE html><html><head><meta charset='utf-8'>"
                + "<meta name='viewport' content='width=device-width,"
                + "initial-scale=1,maximum-scale=1,user-scalable=no'>"
                + "<style>"
                + "html,body{margin:0;padding:0;height:100%;"
                + "background:#202124;overflow:hidden;"
                + "font-family:sans-serif;-webkit-user-select:none}"
                + "#map{position:absolute;inset:0;touch-action:none}"
                + "#tiles{position:absolute;inset:0;overflow:hidden}"
                + "#tiles img{position:absolute;left:0;top:0;"
                + "width:256px;height:256px;transform-origin:0 0;"
                + "will-change:transform;pointer-events:none}"
                + "#route{position:absolute;inset:0;pointer-events:none}"
                + "#attr{position:absolute;right:4px;bottom:4px;"
                + "background:rgba(255,255,255,.75);color:#333;"
                + "font-size:11px;padding:2px 6px;border-radius:4px}"
                + "#note{position:absolute;left:8px;right:8px;top:8px;"
                + "background:rgba(0,0,0,.7);color:#fff;font-size:13px;"
                + "padding:8px;border-radius:8px;display:none}"
                + ".zbtn{position:absolute;right:10px;width:44px;"
                + "height:44px;font-size:24px;border:none;"
                + "border-radius:8px;background:rgba(255,255,255,.9);"
                + "color:#222}"
                + "#zin{top:10px}#zout{top:62px}"
                + "</style></head><body>"
                + "<div id='map'><div id='tiles'></div>"
                + "<canvas id='route'></canvas></div>"
                + "<button class='zbtn' id='zin'>+</button>"
                + "<button class='zbtn' id='zout'>−</button>"
                + "<div id='note'>地圖圖磚載入唔到，檢查網絡；"
                + "路線照樣顯示。</div>"
                + "<div id='attr'>© OpenStreetMap contributors</div>"
                + "<script>"
                + "var SEG=" + segmentsJson + ";"
                + "var map=document.getElementById('map'),"
                + "tiles=document.getElementById('tiles'),"
                + "cv=document.getElementById('route'),"
                + "ctx=cv.getContext('2d');"
                + "function proj(lat,lon){var s=Math.sin("
                + "Math.max(-85.0511,Math.min(85.0511,lat))"
                + "*Math.PI/180);return[(lon+180)/360,"
                + "0.5-Math.log((1+s)/(1-s))/(4*Math.PI)];}"
                + "var pts=SEG.map(function(seg){return seg.map("
                + "function(p){return proj(p[0],p[1]);});});"
                + "var cx=0.5,cy=0.5,zoom=15,tileErr=0,tileOk=0;"
                + "function fit(){var w=map.clientWidth,"
                + "h=map.clientHeight;if(!w||!h)return;"
                + "var minx=1,miny=1,maxx=0,maxy=0,n=0;"
                + "pts.forEach(function(seg){seg.forEach(function(p){"
                + "minx=Math.min(minx,p[0]);maxx=Math.max(maxx,p[0]);"
                + "miny=Math.min(miny,p[1]);maxy=Math.max(maxy,p[1]);"
                + "n++;});});"
                + "cx=(minx+maxx)/2;cy=(miny+maxy)/2;"
                + "var dx=maxx-minx,dy=maxy-miny;"
                + "if(n<2||(dx===0&&dy===0)){zoom=16;return;}"
                + "var zx=dx>0?Math.log2(w*0.85/(256*dx)):19;"
                + "var zy=dy>0?Math.log2(h*0.85/(256*dy)):19;"
                + "zoom=Math.max(3,Math.min(18,Math.min(zx,zy)));}"
                // Persistent tile elements keyed by z/x/y: panning
                // only moves existing <img> nodes via transform and
                // adds/removes edge tiles. Recreating the tile DOM
                // per pointermove (innerHTML) forced reload/repaint
                // of every tile and was the visible flicker.
                + "var tileEls={};"
                + "function getTile(tz,wx,ty){"
                + "var key=tz+'/'+wx+'/'+ty,img=tileEls[key];"
                + "if(img)return img;"
                + "img=document.createElement('img');"
                + "img.draggable=false;img.alt='';"
                + "img.style.visibility='hidden';"
                + "img.onload=function(){"
                + "img.style.visibility='visible';tileGood();};"
                + "img.onerror=function(){tileFail();};"
                + "img.src='https://tile.openstreetmap.org/'"
                + "+key+'.png';"
                + "tiles.appendChild(img);tileEls[key]=img;"
                + "return img;}"
                + "var rafPending=false;"
                + "function scheduleDraw(){if(rafPending)return;"
                + "rafPending=true;"
                + "requestAnimationFrame(function(){"
                + "rafPending=false;draw();});}"
                + "var cvW=0,cvH=0;"
                + "function draw(){var w=map.clientWidth,"
                + "h=map.clientHeight;if(!w||!h)return;"
                + "var tz=Math.max(0,Math.min(19,Math.round(zoom)));"
                + "var scale=Math.pow(2,zoom-tz),ts=256*scale;"
                + "var world=256*Math.pow(2,tz);"
                + "var ox=w/2-cx*world*scale,oy=h/2-cy*world*scale;"
                // One-tile buffer around the viewport so small pans
                // do not churn tile elements at the edges.
                + "var x0=Math.floor(-ox/ts)-1,"
                + "x1=Math.floor((w-ox)/ts)+1,"
                + "y0=Math.floor(-oy/ts)-1,"
                + "y1=Math.floor((h-oy)/ts)+1;"
                + "var maxT=Math.pow(2,tz),seen={};"
                + "for(var tx=x0;tx<=x1;tx++)"
                + "for(var ty=y0;ty<=y1;ty++){"
                + "if(ty<0||ty>=maxT)continue;"
                + "var wx=((tx%maxT)+maxT)%maxT;"
                + "var key=tz+'/'+wx+'/'+ty;"
                + "if(seen[key])continue;seen[key]=1;"
                + "var img=getTile(tz,wx,ty);"
                + "var px2=Math.round(ox+tx*ts),"
                + "py2=Math.round(oy+ty*ts);"
                + "img.style.transform='translate3d('"
                + "+px2+'px,'+py2+'px,0) scale('"
                + "+((ts+1)/256)+')';}"
                + "for(var k in tileEls){if(!seen[k]){"
                + "tiles.removeChild(tileEls[k]);"
                + "delete tileEls[k];}}"
                + "var dpr=window.devicePixelRatio||1;"
                + "if(cvW!==w||cvH!==h){cvW=w;cvH=h;"
                + "cv.width=w*dpr;cv.height=h*dpr;"
                + "cv.style.width=w+'px';cv.style.height=h+'px';}"
                + "ctx.setTransform(dpr,0,0,dpr,0,0);"
                + "ctx.clearRect(0,0,w,h);"
                + "function px(p){return[ox+p[0]*world*scale,"
                + "oy+p[1]*world*scale];}"
                + "ctx.lineJoin='round';ctx.lineCap='round';"
                + "pts.forEach(function(seg){if(seg.length<2)return;"
                + "ctx.beginPath();seg.forEach(function(p,i){"
                + "var q=px(p);if(i===0)ctx.moveTo(q[0],q[1]);"
                + "else ctx.lineTo(q[0],q[1]);});"
                + "ctx.strokeStyle='rgba(255,255,255,0.9)';"
                + "ctx.lineWidth=7;ctx.stroke();"
                + "ctx.strokeStyle='#e53935';ctx.lineWidth=4;"
                + "ctx.stroke();});"
                + "function marker(p,color){var q=px(p);"
                + "ctx.beginPath();ctx.arc(q[0],q[1],8,0,7);"
                + "ctx.fillStyle=color;ctx.fill();"
                + "ctx.lineWidth=3;ctx.strokeStyle='#fff';"
                + "ctx.stroke();}"
                + "var first=pts[0][0],"
                + "lastSeg=pts[pts.length-1],"
                + "last=lastSeg[lastSeg.length-1];"
                + "marker(first,'#2e7d32');marker(last,'#c62828');}"
                + "function tileFail(){tileErr++;"
                + "if(tileErr>2&&tileOk===0)"
                + "document.getElementById('note').style.display="
                + "'block';}"
                + "function tileGood(){tileOk++;"
                + "document.getElementById('note').style.display="
                + "'none';}"
                + "var pointers={},lastPinch=0;"
                + "map.addEventListener('pointerdown',function(e){"
                + "pointers[e.pointerId]=[e.clientX,e.clientY];"
                + "map.setPointerCapture(e.pointerId);});"
                + "map.addEventListener('pointermove',function(e){"
                + "if(!pointers[e.pointerId])return;"
                + "var ids=Object.keys(pointers);"
                + "if(ids.length===1){var p=pointers[e.pointerId];"
                + "var world=256*Math.pow(2,zoom);"
                + "cx-=(e.clientX-p[0])/world;"
                + "cy-=(e.clientY-p[1])/world;"
                + "pointers[e.pointerId]=[e.clientX,e.clientY];"
                + "scheduleDraw();}"
                + "else if(ids.length===2){"
                + "pointers[e.pointerId]=[e.clientX,e.clientY];"
                + "var a=pointers[ids[0]],b=pointers[ids[1]];"
                + "var d=Math.hypot(a[0]-b[0],a[1]-b[1]);"
                + "if(lastPinch>0&&d>0){zoom=Math.max(3,Math.min(19,"
                + "zoom+Math.log2(d/lastPinch)));scheduleDraw();}"
                + "lastPinch=d;}});"
                + "function up(e){delete pointers[e.pointerId];"
                + "if(Object.keys(pointers).length<2)lastPinch=0;}"
                + "map.addEventListener('pointerup',up);"
                + "map.addEventListener('pointercancel',up);"
                + "map.addEventListener('wheel',function(e){"
                + "e.preventDefault();zoom=Math.max(3,Math.min(19,"
                + "zoom+(e.deltaY<0?0.5:-0.5)));scheduleDraw();},"
                + "{passive:false});"
                + "document.getElementById('zin').onclick=function(){"
                + "zoom=Math.min(19,zoom+1);scheduleDraw();};"
                + "document.getElementById('zout').onclick=function(){"
                + "zoom=Math.max(3,zoom-1);scheduleDraw();};"
                + "window.addEventListener('resize',scheduleDraw);"
                + "fit();draw();"
                + "</script></body></html>";
    }

    private String buildGpx(List<Location> points,
                            List<Integer> segments,
                            List<Double> altitudes) {
        SimpleDateFormat iso = new SimpleDateFormat(
                "yyyy-MM-dd'T'HH:mm:ss'Z'", Locale.US);
        iso.setTimeZone(TimeZone.getTimeZone("UTC"));
        StringBuilder sb = new StringBuilder();
        sb.append("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
        sb.append("<gpx version=\"1.1\" creator=\"kk tools\" ")
                .append("xmlns=\"http://www.topografix.com/GPX/1/1\">\n");
        sb.append("<trk><name>運動記錄</name>");
        int openSegment = -1;
        for (int i = 0; i < points.size(); i++) {
            int segment = segments.get(i);
            if (segment != openSegment) {
                if (openSegment != -1) {
                    sb.append("</trkseg>");
                }
                sb.append("\n<trkseg>\n");
                openSegment = segment;
            }
            Location loc = points.get(i);
            sb.append(String.format(Locale.US,
                    "<trkpt lat=\"%.7f\" lon=\"%.7f\">",
                    loc.getLatitude(), loc.getLongitude()));
            double alt = altitudes.get(i);
            if (!Double.isNaN(alt)) {
                sb.append(String.format(Locale.US, "<ele>%.1f</ele>", alt));
            }
            sb.append("<time>").append(iso.format(new Date(loc.getTime())))
                    .append("</time></trkpt>\n");
        }
        if (openSegment != -1) {
            sb.append("</trkseg>");
        }
        sb.append("\n</trk>\n</gpx>\n");
        return sb.toString();
    }

    private String buildCsv(List<Location> points,
                            List<Double> distances,
                            List<Integer> segments,
                            List<Double> altitudes) {
        SimpleDateFormat fmt = new SimpleDateFormat(
                "yyyy-MM-dd HH:mm:ss", Locale.US);
        StringBuilder sb = new StringBuilder();
        sb.append("time,latitude,longitude,altitude_m,speed_kmh,")
                .append("distance_m,segment\n");
        for (int i = 0; i < points.size(); i++) {
            Location loc = points.get(i);
            double alt = altitudes.get(i);
            sb.append(fmt.format(new Date(loc.getTime()))).append(',')
                    .append(String.format(Locale.US, "%.7f,%.7f,",
                            loc.getLatitude(), loc.getLongitude()))
                    .append(Double.isNaN(alt) ? ""
                            : String.format(Locale.US, "%.1f", alt))
                    .append(',')
                    .append(loc.hasSpeed()
                            ? String.format(Locale.US, "%.1f",
                                    loc.getSpeed() * 3.6) : "")
                    .append(',')
                    .append(String.format(Locale.US, "%.1f",
                            distances.get(i)))
                    .append(',')
                    .append(segments.get(i))
                    .append('\n');
        }
        return sb.toString();
    }

    // ---------- Wi-Fi ----------

    private boolean hasLocationPermission() {
        return checkSelfPermission(Manifest.permission.ACCESS_FINE_LOCATION)
                == PackageManager.PERMISSION_GRANTED;
    }

    private void registerWifiCallback() {
        if (wifiCallback != null) {
            return;
        }
        ConnectivityManager connectivity =
                getSystemService(ConnectivityManager.class);
        if (connectivity == null) {
            return;
        }
        wifiCallback = new ConnectivityManager.NetworkCallback() {
            @Override
            public void onAvailable(Network network) {
                mainHandler.post(() -> {
                    if (currentScreen == SCREEN_WIFI) {
                        renderWifi();
                    }
                });
            }

            @Override
            public void onLost(Network network) {
                mainHandler.post(() -> {
                    if (currentScreen == SCREEN_WIFI) {
                        renderWifi();
                    }
                });
            }

            @Override
            public void onCapabilitiesChanged(Network network,
                                              NetworkCapabilities capabilities) {
                mainHandler.post(() -> {
                    if (currentScreen == SCREEN_WIFI) {
                        renderWifi();
                    }
                });
            }
        };
        try {
            NetworkRequest request = new NetworkRequest.Builder()
                    .addTransportType(NetworkCapabilities.TRANSPORT_WIFI)
                    .build();
            connectivity.registerNetworkCallback(request, wifiCallback);
        } catch (Exception ignored) {
            wifiCallback = null;
        }
    }

    private void unregisterWifiCallback() {
        if (wifiCallback == null) {
            return;
        }
        ConnectivityManager connectivity =
                getSystemService(ConnectivityManager.class);
        if (connectivity != null) {
            try {
                connectivity.unregisterNetworkCallback(wifiCallback);
            } catch (Exception ignored) {
            }
        }
        wifiCallback = null;
    }

    private void renderWifi() {
        wifiRows.removeAllViews();
        wifiLocationButton.setVisibility(View.GONE);

        WifiManager wifiManager = (WifiManager) getApplicationContext()
                .getSystemService(Context.WIFI_SERVICE);
        ConnectivityManager connectivity =
                getSystemService(ConnectivityManager.class);
        if (wifiManager == null || connectivity == null) {
            wifiStatus.setText("讀唔到 Wi-Fi 資料");
            return;
        }
        if (!wifiManager.isWifiEnabled()) {
            wifiStatus.setText("Wi-Fi 未開");
            addInfoRow(wifiRows, "狀態", "開咗 Wi-Fi 先再重新整理");
            return;
        }

        // Find the Wi-Fi network itself, not just the active network:
        // with a VPN running (e.g. full-tunnel OpenVPN) the active
        // network is the VPN, and its LinkProperties would show the
        // tunnel's IP/gateway/DNS instead of the Wi-Fi LAN's.
        Network active = connectivity.getActiveNetwork();
        Network wifiNetwork = null;
        NetworkCapabilities capabilities = null;
        boolean vpnActive = false;
        for (Network network : connectivity.getAllNetworks()) {
            NetworkCapabilities caps =
                    connectivity.getNetworkCapabilities(network);
            if (caps == null) {
                continue;
            }
            if (network.equals(active)
                    && caps.hasTransport(NetworkCapabilities.TRANSPORT_VPN)) {
                vpnActive = true;
            }
            if (caps.hasTransport(NetworkCapabilities.TRANSPORT_WIFI)
                    && !caps.hasTransport(NetworkCapabilities.TRANSPORT_VPN)) {
                // Prefer the active network if it is plain Wi-Fi.
                if (wifiNetwork == null || network.equals(active)) {
                    wifiNetwork = network;
                    capabilities = caps;
                }
            }
        }
        if (wifiNetwork == null) {
            wifiStatus.setText("未連接 Wi-Fi 網絡");
            addInfoRow(wifiRows, "狀態", "而家唔係用緊 Wi-Fi 上網");
            return;
        }

        WifiInfo info = null;
        if (Build.VERSION.SDK_INT >= 31
                && capabilities.getTransportInfo() instanceof WifiInfo) {
            info = (WifiInfo) capabilities.getTransportInfo();
        }
        if (info == null) {
            // Deprecated on API 31+ but still the only route on older
            // Android, and a fallback if transport info is absent.
            info = wifiManager.getConnectionInfo();
        }

        wifiStatus.setText("已連接 Wi-Fi");
        if (vpnActive) {
            addInfoRow(wifiRows, "VPN", "使用中（以下係 Wi-Fi 本身嘅資料）");
        }

        String ssid = info != null ? cleanSsid(info.getSSID()) : null;
        if (ssid != null) {
            addInfoRow(wifiRows, "網絡名稱", ssid);
        } else if (!hasLocationPermission()) {
            // Android hides the SSID unless the app holds location
            // permission; only ask when the user taps the button.
            addInfoRow(wifiRows, "網絡名稱",
                    "需要定位權限先睇到，請揀「精確位置」（大概位置睇唔到）");
            wifiLocationButton.setVisibility(View.VISIBLE);
        } else {
            addInfoRow(wifiRows, "網絡名稱", "讀唔到（可能要開定位服務）");
        }

        if (info != null) {
            String bssid = info.getBSSID();
            if (bssid != null && !"02:00:00:00:00:00".equals(bssid)) {
                addInfoRow(wifiRows, "存取點 MAC", bssid);
            }
            int rssi = info.getRssi();
            if (rssi != -127 && rssi != 0) {
                int level = WifiManager.calculateSignalLevel(rssi, 5);
                addInfoRow(wifiRows, "訊號強度",
                        rssi + " dBm（" + signalLevelText(level) + "）");
            }
            int linkSpeed = info.getLinkSpeed();
            if (linkSpeed > 0) {
                addInfoRow(wifiRows, "連接速度", linkSpeed + " Mbps");
            }
            if (Build.VERSION.SDK_INT >= 30) {
                String standard = wifiStandardText(info.getWifiStandard());
                if (standard != null) {
                    addInfoRow(wifiRows, "Wi-Fi 制式", standard);
                }
            }
            int frequency = info.getFrequency();
            if (frequency > 0) {
                addInfoRow(wifiRows, "頻段", frequencyText(frequency));
            }
        }

        LinkProperties link = connectivity.getLinkProperties(wifiNetwork);
        boolean shownIp = false;
        if (link != null) {
            for (LinkAddress address : link.getLinkAddresses()) {
                InetAddress inet = address.getAddress();
                if (inet instanceof Inet4Address) {
                    addInfoRow(wifiRows, "IP 地址", inet.getHostAddress());
                    shownIp = true;
                }
            }
            for (RouteInfo route : link.getRoutes()) {
                InetAddress gateway = route.getGateway();
                if (route.isDefaultRoute() && gateway instanceof Inet4Address) {
                    addInfoRow(wifiRows, "閘道", gateway.getHostAddress());
                    break;
                }
            }
            StringBuilder dns = new StringBuilder();
            for (InetAddress server : link.getDnsServers()) {
                if (dns.length() > 0) {
                    dns.append("、");
                }
                dns.append(server.getHostAddress());
            }
            if (dns.length() > 0) {
                addInfoRow(wifiRows, "DNS", dns.toString());
            }
        }
        if (!shownIp) {
            DhcpInfo dhcp = wifiManager.getDhcpInfo();
            if (dhcp != null && dhcp.ipAddress != 0) {
                addInfoRow(wifiRows, "IP 地址", formatIpv4(dhcp.ipAddress));
            }
        }
    }

    /** SSID comes back quoted, or as &lt;unknown ssid&gt; when redacted. */
    private String cleanSsid(String ssid) {
        if (ssid == null) {
            return null;
        }
        String cleaned = ssid.trim();
        if (cleaned.length() >= 2 && cleaned.startsWith("\"")
                && cleaned.endsWith("\"")) {
            cleaned = cleaned.substring(1, cleaned.length() - 1);
        }
        if (cleaned.isEmpty() || "<unknown ssid>".equals(cleaned)) {
            return null;
        }
        return cleaned;
    }

    private String signalLevelText(int level) {
        switch (level) {
            case 4:
                return "極強";
            case 3:
                return "強";
            case 2:
                return "中";
            case 1:
                return "弱";
            default:
                return "極弱";
        }
    }

    private String wifiStandardText(int standard) {
        switch (standard) {
            case 4: // WIFI_STANDARD_11N
                return "Wi-Fi 4 (802.11n)";
            case 5: // WIFI_STANDARD_11AC
                return "Wi-Fi 5 (802.11ac)";
            case 6: // WIFI_STANDARD_11AX
                return "Wi-Fi 6 (802.11ax)";
            case 7: // WIFI_STANDARD_11AD
                return "WiGig (802.11ad)";
            case 8: // WIFI_STANDARD_11BE
                return "Wi-Fi 7 (802.11be)";
            default:
                return null;
        }
    }

    private String frequencyText(int frequencyMhz) {
        String band;
        int channel = -1;
        if (frequencyMhz < 2500) {
            band = "2.4 GHz";
            channel = frequencyMhz == 2484 ? 14 : (frequencyMhz - 2407) / 5;
        } else if (frequencyMhz < 5925) {
            band = "5 GHz";
            channel = (frequencyMhz - 5000) / 5;
        } else {
            band = "6 GHz";
            channel = (frequencyMhz - 5950) / 5;
        }
        String text = band + "（" + frequencyMhz + " MHz";
        if (channel > 0) {
            text += "，頻道 " + channel;
        }
        return text + "）";
    }

    private String formatIpv4(int ip) {
        return (ip & 0xFF) + "." + ((ip >> 8) & 0xFF) + "."
                + ((ip >> 16) & 0xFF) + "." + ((ip >> 24) & 0xFF);
    }

    // ---------- Storage + RAM ----------

    private void renderStorage() {
        storageRows.removeAllViews();

        StatFs stat = new StatFs(Environment.getDataDirectory().getPath());
        long total = stat.getTotalBytes();
        long free = stat.getAvailableBytes();
        long used = total - free;
        addUsageBar(storageRows, "內置儲存", used, total);
        addInfoRow(storageRows, "儲存總量", formatBytes(total));
        addInfoRow(storageRows, "已用", formatBytes(used)
                + "（" + percentText(used, total) + "）");
        addInfoRow(storageRows, "可用", formatBytes(free));
        long cache = directorySize(getCacheDir())
                + directorySize(getExternalCacheDir());
        addInfoRow(storageRows, "本 App 快取", formatBytes(cache));

        ActivityManager activityManager = getSystemService(ActivityManager.class);
        if (activityManager != null) {
            ActivityManager.MemoryInfo memory = new ActivityManager.MemoryInfo();
            activityManager.getMemoryInfo(memory);
            long ramUsed = memory.totalMem - memory.availMem;
            addUsageBar(storageRows, "RAM", ramUsed, memory.totalMem);
            addInfoRow(storageRows, "RAM 總量", formatBytes(memory.totalMem));
            addInfoRow(storageRows, "RAM 已用", formatBytes(ramUsed)
                    + "（" + percentText(ramUsed, memory.totalMem) + "）");
            addInfoRow(storageRows, "RAM 可用", formatBytes(memory.availMem));
            if (memory.lowMemory) {
                addInfoRow(storageRows, "記憶體狀態", "系統記憶體緊張");
            }
        }
    }

    /** Label plus a two-part bar: primary = used, outline = free. */
    private void addUsageBar(LinearLayout parent, String label,
                             long used, long total) {
        TextView title = new TextView(this);
        title.setText(label + "用量 " + percentText(used, total));
        title.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
        title.setTextColor(getColor(R.color.md_on_surface));
        LinearLayout.LayoutParams titleParams = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        titleParams.topMargin = dp(8);
        title.setLayoutParams(titleParams);
        parent.addView(title);

        LinearLayout bar = new LinearLayout(this);
        bar.setOrientation(LinearLayout.HORIZONTAL);
        LinearLayout.LayoutParams barParams = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT, dp(14));
        barParams.topMargin = dp(6);
        bar.setLayoutParams(barParams);

        float usedFraction = total > 0 ? (float) used / total : 0f;
        View usedPart = new View(this);
        usedPart.setBackgroundColor(getColor(R.color.md_primary));
        usedPart.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, usedFraction));
        View freePart = new View(this);
        freePart.setBackgroundColor(getColor(R.color.md_outline_variant));
        freePart.setLayoutParams(new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.MATCH_PARENT, 1f - usedFraction));
        bar.addView(usedPart);
        bar.addView(freePart);
        parent.addView(bar);
    }

    private String percentText(long part, long total) {
        if (total <= 0) {
            return "未知";
        }
        return Math.round(part * 100f / total) + "%";
    }

    private String formatBytes(long bytes) {
        if (bytes < 1024) {
            return bytes + " B";
        }
        double value = bytes;
        String[] units = {"KB", "MB", "GB", "TB"};
        int unit = -1;
        while (value >= 1024 && unit < units.length - 1) {
            value /= 1024;
            unit++;
        }
        return String.format(Locale.getDefault(), "%.1f %s", value, units[unit]);
    }

    private long directorySize(File dir) {
        if (dir == null || !dir.exists()) {
            return 0;
        }
        long size = 0;
        File[] files = dir.listFiles();
        if (files != null) {
            for (File file : files) {
                size += file.isDirectory() ? directorySize(file) : file.length();
            }
        }
        return size;
    }

    // ---------- Level + compass ----------

    private void registerSensors() {
        if (sensorManager == null || sensorsRegistered) {
            return;
        }
        boolean any = false;
        if (accelerometerSensor != null) {
            any |= sensorManager.registerListener(sensorListener,
                    accelerometerSensor, SensorManager.SENSOR_DELAY_UI);
        }
        if (rotationVectorSensor != null) {
            any |= sensorManager.registerListener(sensorListener,
                    rotationVectorSensor, SensorManager.SENSOR_DELAY_UI);
        } else if (magneticSensor != null) {
            any |= sensorManager.registerListener(sensorListener,
                    magneticSensor, SensorManager.SENSOR_DELAY_UI);
        }
        sensorsRegistered = any;
    }

    private void unregisterSensors() {
        if (sensorManager != null && sensorsRegistered) {
            sensorManager.unregisterListener(sensorListener);
        }
        sensorsRegistered = false;
    }

    private void renderLevel() {
        if (accelerometerSensor == null) {
            levelText.setText("呢部機冇加速度感應器，用唔到水平儀。");
            return;
        }
        if (!gravityReady) {
            levelText.setText("載入緊…");
            return;
        }
        // Accelerometer axes follow the device's natural (portrait)
        // orientation, not the screen: remap into screen axes when
        // rotated, or the bubble and the 左右/前後 readings point the
        // wrong way in landscape. Same remap as the compass below.
        float screenX;
        float screenY;
        int rotation = getWindowManager().getDefaultDisplay().getRotation();
        switch (rotation) {
            case Surface.ROTATION_90:
                screenX = gravity[1];
                screenY = -gravity[0];
                break;
            case Surface.ROTATION_180:
                screenX = -gravity[0];
                screenY = -gravity[1];
                break;
            case Surface.ROTATION_270:
                screenX = -gravity[1];
                screenY = gravity[0];
                break;
            default:
                screenX = gravity[0];
                screenY = gravity[1];
                break;
        }
        levelView.setTilt(screenX, screenY);
        double rollDeg = Math.toDegrees(Math.atan2(screenX, gravity[2]));
        double pitchDeg = Math.toDegrees(Math.atan2(screenY, gravity[2]));
        boolean level = Math.abs(screenX) < 0.35f
                && Math.abs(screenY) < 0.35f;
        levelText.setText(String.format(Locale.getDefault(),
                "左右傾斜 %.1f° ・ 前後傾斜 %.1f°%s",
                rollDeg, pitchDeg, level ? " ・ 已水平" : ""));
    }

    private void updateCompassFromAccelMagnetic() {
        if (!gravityReady || !magneticReady) {
            return;
        }
        float[] matrix = new float[9];
        if (SensorManager.getRotationMatrix(matrix, null, gravity, magneticValues)) {
            updateCompassFromMatrix(matrix);
        }
    }

    private void updateCompassFromMatrix(float[] matrix) {
        // getOrientation assumes the natural (portrait) orientation;
        // remap when the display is rotated so the heading stays true.
        int rotation = getWindowManager().getDefaultDisplay().getRotation();
        float[] remapped = new float[9];
        boolean ok;
        switch (rotation) {
            case Surface.ROTATION_90:
                ok = SensorManager.remapCoordinateSystem(matrix,
                        SensorManager.AXIS_Y, SensorManager.AXIS_MINUS_X, remapped);
                break;
            case Surface.ROTATION_180:
                ok = SensorManager.remapCoordinateSystem(matrix,
                        SensorManager.AXIS_MINUS_X, SensorManager.AXIS_MINUS_Y,
                        remapped);
                break;
            case Surface.ROTATION_270:
                ok = SensorManager.remapCoordinateSystem(matrix,
                        SensorManager.AXIS_MINUS_Y, SensorManager.AXIS_X, remapped);
                break;
            default:
                remapped = matrix;
                ok = true;
                break;
        }
        if (!ok) {
            return;
        }
        float[] orientation = new float[3];
        SensorManager.getOrientation(remapped, orientation);
        float azimuth = (float) Math.toDegrees(orientation[0]);
        azimuth = (azimuth + 360f) % 360f;
        if (compassAzimuth < 0) {
            compassAzimuth = azimuth;
        } else {
            // Circular low-pass so the dial does not jitter or spin
            // the long way round across north.
            float delta = ((azimuth - compassAzimuth + 540f) % 360f) - 180f;
            compassAzimuth = (compassAzimuth + delta * 0.15f + 360f) % 360f;
        }
        renderCompass();
    }

    private void renderCompass() {
        if (rotationVectorSensor == null && magneticSensor == null) {
            compassText.setText("呢部機冇方向感應器，用唔到指南針。");
            return;
        }
        if (compassAzimuth < 0) {
            compassText.setText("載入緊…（郁吓部機校準）");
            return;
        }
        compassView.setAzimuth(compassAzimuth);
        compassText.setText(String.format(Locale.getDefault(), "%s %.0f°",
                cardinalText(compassAzimuth), compassAzimuth));
    }

    private String cardinalText(float azimuth) {
        String[] names = {"北", "東北", "東", "東南",
                "南", "西南", "西", "西北"};
        int index = Math.round(azimuth / 45f) % 8;
        return names[index];
    }

    /** Bubble level dial: bubble drifts toward the raised side. */
    private static class LevelView extends View {
        private final Paint ringPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint crossPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint bubblePaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private float tiltX = 0f; // accelerometer x, m/s^2
        private float tiltY = 0f;

        LevelView(Context context) {
            super(context);
            ringPaint.setStyle(Paint.Style.STROKE);
            ringPaint.setStrokeWidth(3f);
            ringPaint.setColor(Color.parseColor("#938F99"));
            crossPaint.setStyle(Paint.Style.STROKE);
            crossPaint.setStrokeWidth(2f);
            crossPaint.setColor(Color.parseColor("#49454F"));
            bubblePaint.setStyle(Paint.Style.FILL);
            bubblePaint.setColor(Color.parseColor("#D0BCFF"));
        }

        void setTilt(float x, float y) {
            tiltX = x;
            tiltY = y;
            invalidate();
        }

        @Override
        protected void onDraw(Canvas canvas) {
            super.onDraw(canvas);
            float cx = getWidth() / 2f;
            float cy = getHeight() / 2f;
            float radius = Math.min(cx, cy) - 8f;
            canvas.drawCircle(cx, cy, radius, ringPaint);
            canvas.drawCircle(cx, cy, radius * 0.18f, crossPaint);
            canvas.drawLine(cx - radius, cy, cx + radius, cy, crossPaint);
            canvas.drawLine(cx, cy - radius, cx, cy + radius, crossPaint);

            float bubbleRadius = radius * 0.16f;
            float maxOffset = radius - bubbleRadius - 4f;
            // Bubble moves toward the raised side: +x when the right
            // edge is up, up-screen when the top edge is up.
            float offsetX = clamp(tiltX / 9.81f, -1f, 1f) * maxOffset;
            float offsetY = -clamp(tiltY / 9.81f, -1f, 1f) * maxOffset;
            boolean level = Math.abs(tiltX) < 0.35f && Math.abs(tiltY) < 0.35f;
            bubblePaint.setColor(Color.parseColor(level ? "#7FD08C" : "#D0BCFF"));
            canvas.drawCircle(cx + offsetX, cy + offsetY, bubbleRadius, bubblePaint);
        }

        private float clamp(float value, float min, float max) {
            return Math.max(min, Math.min(max, value));
        }
    }

    /** Compass dial: cardinals rotate under a fixed needle at the top. */
    private static class CompassView extends View {
        private final Paint ringPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint tickPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint textPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint northPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint needlePaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private float azimuth = 0f;

        CompassView(Context context) {
            super(context);
            ringPaint.setStyle(Paint.Style.STROKE);
            ringPaint.setStrokeWidth(3f);
            ringPaint.setColor(Color.parseColor("#938F99"));
            tickPaint.setStyle(Paint.Style.STROKE);
            tickPaint.setStrokeWidth(2f);
            tickPaint.setColor(Color.parseColor("#49454F"));
            textPaint.setColor(Color.parseColor("#E6E0E9"));
            textPaint.setTextAlign(Paint.Align.CENTER);
            northPaint.setColor(Color.parseColor("#D0BCFF"));
            northPaint.setTextAlign(Paint.Align.CENTER);
            northPaint.setTypeface(Typeface.DEFAULT_BOLD);
            needlePaint.setStyle(Paint.Style.FILL);
            needlePaint.setColor(Color.parseColor("#D0BCFF"));
        }

        void setAzimuth(float degrees) {
            azimuth = degrees;
            invalidate();
        }

        @Override
        protected void onDraw(Canvas canvas) {
            super.onDraw(canvas);
            float cx = getWidth() / 2f;
            float cy = getHeight() / 2f;
            float radius = Math.min(cx, cy) - 8f;
            canvas.drawCircle(cx, cy, radius, ringPaint);

            textPaint.setTextSize(radius * 0.22f);
            northPaint.setTextSize(radius * 0.26f);
            String[] labels = {"北", "東", "南", "西"};
            for (int i = 0; i < 12; i++) {
                double angle = Math.toRadians(i * 30f - azimuth - 90f);
                float inner = radius * (i % 3 == 0 ? 0.82f : 0.9f);
                canvas.drawLine(
                        cx + (float) Math.cos(angle) * inner,
                        cy + (float) Math.sin(angle) * inner,
                        cx + (float) Math.cos(angle) * radius,
                        cy + (float) Math.sin(angle) * radius,
                        tickPaint);
            }
            for (int i = 0; i < 4; i++) {
                double angle = Math.toRadians(i * 90f - azimuth - 90f);
                float labelRadius = radius * 0.66f;
                float x = cx + (float) Math.cos(angle) * labelRadius;
                float y = cy + (float) Math.sin(angle) * labelRadius
                        + radius * 0.08f;
                canvas.drawText(labels[i], x, y, i == 0 ? northPaint : textPaint);
            }

            // Fixed needle pointing up (the way the phone faces).
            android.graphics.Path needle = new android.graphics.Path();
            needle.moveTo(cx, cy - radius - 2f);
            needle.lineTo(cx - radius * 0.07f, cy - radius * 0.78f);
            needle.lineTo(cx + radius * 0.07f, cy - radius * 0.78f);
            needle.close();
            canvas.drawPath(needle, needlePaint);
        }
    }

    // ---------- Flashlight ----------

    /** Back camera with a flash if there is one, else any flash camera. */
    private String findTorchCameraId() {
        if (cameraManager == null) {
            return null;
        }
        String fallback = null;
        try {
            for (String id : cameraManager.getCameraIdList()) {
                CameraCharacteristics characteristics =
                        cameraManager.getCameraCharacteristics(id);
                Boolean flash = characteristics.get(
                        CameraCharacteristics.FLASH_INFO_AVAILABLE);
                if (flash != null && flash) {
                    Integer facing = characteristics.get(
                            CameraCharacteristics.LENS_FACING);
                    if (facing != null
                            && facing == CameraCharacteristics.LENS_FACING_BACK) {
                        return id;
                    }
                    if (fallback == null) {
                        fallback = id;
                    }
                }
            }
        } catch (Exception ignored) {
        }
        return fallback;
    }

    private void registerTorchCallback() {
        if (cameraManager == null || torchCameraId == null
                || torchCallbackRegistered) {
            return;
        }
        try {
            cameraManager.registerTorchCallback(torchCallback, mainHandler);
            torchCallbackRegistered = true;
        } catch (Exception ignored) {
        }
    }

    private void unregisterTorchCallback() {
        if (cameraManager == null || !torchCallbackRegistered) {
            return;
        }
        try {
            cameraManager.unregisterTorchCallback(torchCallback);
        } catch (Exception ignored) {
        }
        torchCallbackRegistered = false;
    }

    /**
     * Set up the brightness slider. Multi-level torch needs Android 13+
     * and hardware reporting more than one strength level; otherwise
     * the slider is disabled with an explanation instead of faking it.
     */
    private void initTorchBrightness() {
        if (Build.VERSION.SDK_INT >= 33 && cameraManager != null
                && torchCameraId != null) {
            try {
                CameraCharacteristics characteristics =
                        cameraManager.getCameraCharacteristics(torchCameraId);
                Integer max = characteristics.get(CameraCharacteristics
                        .FLASH_INFO_STRENGTH_MAXIMUM_LEVEL);
                Integer def = characteristics.get(CameraCharacteristics
                        .FLASH_INFO_STRENGTH_DEFAULT_LEVEL);
                if (max != null && max > 1) {
                    torchMaxLevel = max;
                    torchLevel = def != null
                            ? Math.max(1, Math.min(max, def)) : max;
                }
            } catch (Exception ignored) {
            }
        }
        if (torchMaxLevel > 1) {
            flashlightBrightnessSeek.setMax(torchMaxLevel - 1);
            flashlightBrightnessSeek.setProgress(torchLevel - 1);
            flashlightBrightnessSeek.setEnabled(true);
        } else {
            flashlightBrightnessSeek.setEnabled(false);
        }
        flashlightBrightnessSeek.setOnSeekBarChangeListener(
                new SeekBar.OnSeekBarChangeListener() {
                    @Override
                    public void onProgressChanged(SeekBar seekBar,
                            int progress, boolean fromUser) {
                        torchLevel = progress + 1;
                        renderTorchBrightnessLabel();
                        if (fromUser && torchOn && !sosRunning) {
                            // Apply live while the lamp is on. During
                            // SOS the next on-phase picks the new level.
                            setTorch(true, false);
                        }
                    }

                    @Override
                    public void onStartTrackingTouch(SeekBar seekBar) {
                    }

                    @Override
                    public void onStopTrackingTouch(SeekBar seekBar) {
                    }
                });
        renderTorchBrightnessLabel();
    }

    private void renderTorchBrightnessLabel() {
        if (torchMaxLevel > 1) {
            int percent = Math.round(
                    torchLevel * 100f / torchMaxLevel);
            flashlightBrightnessLabel.setText(
                    "亮度 " + percent + "%（第 " + torchLevel
                            + " / " + torchMaxLevel + " 級）");
        } else {
            flashlightBrightnessLabel.setText(
                    "亮度：呢部機唔支援調教（要 Android 13 或以上兼硬件支援多級亮度）");
        }
    }

    private void setTorch(boolean on, boolean reportError) {
        if (cameraManager == null || torchCameraId == null) {
            return;
        }
        try {
            if (on && Build.VERSION.SDK_INT >= 33 && torchMaxLevel > 1) {
                cameraManager.turnOnTorchWithStrengthLevel(
                        torchCameraId, torchLevel);
            } else {
                cameraManager.setTorchMode(torchCameraId, on);
            }
            torchOn = on;
            torchUnavailable = false;
        } catch (CameraAccessException | IllegalArgumentException e) {
            // Camera in use by another app, or torch busy.
            torchUnavailable = true;
            if (reportError && currentScreen == SCREEN_FLASHLIGHT) {
                flashlightStatus.setText("開唔到閃光燈，可能相機俾其他 App 用緊。");
            }
        }
        if (currentScreen == SCREEN_FLASHLIGHT) {
            renderFlashlight();
        }
    }

    private void startSos() {
        if (torchCameraId == null) {
            renderFlashlight();
            return;
        }
        sosRunning = true;
        sosStep = 0;
        mainHandler.removeCallbacks(sosRunnable);
        mainHandler.post(sosRunnable);
        renderFlashlight();
    }

    private void stopSos() {
        sosRunning = false;
        mainHandler.removeCallbacks(sosRunnable);
    }

    private void renderFlashlight() {
        if (torchCameraId == null) {
            flashlightStatus.setText("呢部機冇閃光燈，用唔到手電筒。");
            flashlightToggleButton.setEnabled(false);
            flashlightSosButton.setEnabled(false);
            flashlightBrightnessSeek.setEnabled(false);
            return;
        }
        flashlightToggleButton.setEnabled(true);
        flashlightSosButton.setEnabled(true);
        if (sosRunning && torchUnavailable) {
            // SOS loop keeps retrying, but the lamp is not actually
            // flashing right now — say so instead of masking it.
            flashlightStatus.setText(
                    "SOS 模式運行中，但閃光燈暫時用唔到（相機可能俾其他 App 用緊），會自動重試");
        } else if (sosRunning) {
            flashlightStatus.setText("SOS 模式運行中（… --- …）");
        } else if (torchUnavailable) {
            flashlightStatus.setText("閃光燈暫時用唔到，可能相機俾其他 App 用緊。");
        } else {
            flashlightStatus.setText(torchOn ? "燈開咗" : "燈熄咗");
        }
        flashlightToggleButton.setText(torchOn && !sosRunning ? "熄燈" : "開燈");
        flashlightSosButton.setText(sosRunning ? "停止 SOS" : "SOS 模式");
    }

    // ---------- Device + sensors ----------

    private void renderDeviceInfo() {
        deviceRows.removeAllViews();
        addInfoRow(deviceRows, "裝置",
                Build.MANUFACTURER + " " + Build.MODEL);
        addInfoRow(deviceRows, "Android",
                Build.VERSION.RELEASE + "（API " + Build.VERSION.SDK_INT + "）");
        addInfoRow(deviceRows, "CPU ABI",
                Build.SUPPORTED_ABIS == null ? "未知"
                        : String.join(", ", Build.SUPPORTED_ABIS));
        DisplayMetrics metrics = new DisplayMetrics();
        float refreshRate = 0f;
        try {
            android.view.Display display =
                    getWindowManager().getDefaultDisplay();
            display.getRealMetrics(metrics);
            refreshRate = display.getRefreshRate();
        } catch (Exception ignored) {
            metrics = getResources().getDisplayMetrics();
        }
        addInfoRow(deviceRows, "螢幕",
                metrics.widthPixels + " × " + metrics.heightPixels
                        + "，density " + metrics.densityDpi + " dpi"
                        + (refreshRate > 0
                                ? String.format(Locale.US, "，%.0f Hz", refreshRate)
                                : ""));
        long uptimeMs = SystemClock.elapsedRealtime();
        long days = uptimeMs / 86400000L;
        long hours = (uptimeMs / 3600000L) % 24;
        long minutes = (uptimeMs / 60000L) % 60;
        addInfoRow(deviceRows, "開機時長",
                (days > 0 ? days + " 日 " : "") + hours + " 小時 " + minutes + " 分鐘");
    }

    private String sensorLabel(Sensor sensor) {
        return sensor.getName() + "（" + sensor.getVendor() + "）";
    }

    private String formatSensorValues(float[] values) {
        if (values == null || values.length == 0) {
            return "冇讀數";
        }
        StringBuilder sb = new StringBuilder();
        int count = Math.min(values.length, 4);
        for (int i = 0; i < count; i++) {
            if (i > 0) {
                sb.append("，");
            }
            sb.append(String.format(Locale.US, "%.2f", values[i]));
        }
        if (values.length > count) {
            sb.append(" …");
        }
        return sb.toString();
    }

    private void buildSensorList() {
        sensorRows.removeAllViews();
        sensorValueViews.clear();
        sensorLastUpdate.clear();
        if (sensorManager == null) {
            addInfoRow(sensorRows, "感應器", "呢部機讀唔到感應器清單");
            return;
        }
        List<Sensor> sensors = sensorManager.getSensorList(Sensor.TYPE_ALL);
        if (sensors == null || sensors.isEmpty()) {
            addInfoRow(sensorRows, "感應器", "冇偵測到任何感應器");
            return;
        }
        for (Sensor sensor : sensors) {
            TextView row = new TextView(this);
            String note;
            if (sensor.getType() == Sensor.TYPE_HEART_RATE) {
                // Needs BODY_SENSORS permission; this tool adds no new
                // sensitive permissions, so it is listed but not read.
                note = "需要身體感應器權限，唔讀取";
            } else {
                note = "等待讀數…";
            }
            row.setText(sensorLabel(sensor) + "\n" + note);
            row.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14);
            row.setTextColor(getColor(R.color.md_on_surface));
            row.setBackgroundResource(R.drawable.bg_device);
            int pad = dp(14);
            row.setPadding(pad, pad, pad, pad);
            LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT);
            params.topMargin = dp(8);
            row.setLayoutParams(params);
            sensorRows.addView(row);
            sensorValueViews.put(sensor, row);
        }
    }

    private void registerAllSensors() {
        if (sensorManager == null || allSensorsRegistered) {
            return;
        }
        boolean any = false;
        for (Sensor sensor : sensorValueViews.keySet()) {
            if (sensor.getType() == Sensor.TYPE_HEART_RATE) {
                continue;
            }
            try {
                any |= sensorManager.registerListener(
                        allSensorListener, sensor, SensorManager.SENSOR_DELAY_UI);
            } catch (Exception ignored) {
                // One bad sensor must not take the whole list down.
            }
        }
        allSensorsRegistered = any;
    }

    private void unregisterAllSensors() {
        if (sensorManager != null && allSensorsRegistered) {
            sensorManager.unregisterListener(allSensorListener);
        }
        allSensorsRegistered = false;
    }

    // ---------- Screen test ----------

    private void startColorTest(int index) {
        exitColorTest();
        colorTestIndex = index;
        FrameLayout overlay = new FrameLayout(this);
        overlay.setBackgroundColor(COLOR_TEST_COLORS[colorTestIndex]);
        TextView hint = new TextView(this);
        hint.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14);
        hint.setPadding(dp(16), dp(12), dp(16), dp(12));
        FrameLayout.LayoutParams hintParams = new FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.WRAP_CONTENT,
                FrameLayout.LayoutParams.WRAP_CONTENT, Gravity.BOTTOM | Gravity.CENTER_HORIZONTAL);
        overlay.addView(hint, hintParams);
        overlay.setOnClickListener(v -> {
            colorTestIndex = (colorTestIndex + 1) % COLOR_TEST_COLORS.length;
            overlay.setBackgroundColor(COLOR_TEST_COLORS[colorTestIndex]);
            updateColorTestHint(hint);
        });
        overlay.setOnLongClickListener(v -> {
            exitColorTest();
            return true;
        });
        updateColorTestHint(hint);
        getWindow().addContentView(overlay, new ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT));
        colorTestOverlay = overlay;
    }

    private void updateColorTestHint(TextView hint) {
        hint.setText(COLOR_TEST_NAMES[colorTestIndex]
                + "色：撳一下轉下一隻色，長按或者返回掣離開");
        // Keep the hint readable on white as well as on dark colours.
        hint.setTextColor(colorTestIndex == 3 ? Color.BLACK : Color.WHITE);
    }

    private void exitColorTest() {
        if (colorTestOverlay != null) {
            ViewGroup parent = (ViewGroup) colorTestOverlay.getParent();
            if (parent != null) {
                parent.removeView(colorTestOverlay);
            }
            colorTestOverlay = null;
        }
    }

    private class TouchTestView extends View {
        private final Map<Integer, float[]> points = new HashMap<>();
        private final Paint paint = new Paint(Paint.ANTI_ALIAS_FLAG);

        TouchTestView(Context context) {
            super(context);
            paint.setStyle(Paint.Style.STROKE);
            paint.setStrokeWidth(dp(2));
        }

        @Override
        public boolean onTouchEvent(MotionEvent event) {
            if (getParent() != null) {
                getParent().requestDisallowInterceptTouchEvent(true);
            }
            int action = event.getActionMasked();
            if (action == MotionEvent.ACTION_UP
                    || action == MotionEvent.ACTION_CANCEL) {
                points.clear();
            } else {
                if (action == MotionEvent.ACTION_POINTER_UP) {
                    points.remove(event.getPointerId(event.getActionIndex()));
                }
                for (int i = 0; i < event.getPointerCount(); i++) {
                    int id = event.getPointerId(i);
                    if (action == MotionEvent.ACTION_POINTER_UP
                            && id == event.getPointerId(event.getActionIndex())) {
                        continue;
                    }
                    points.put(id, new float[]{event.getX(i), event.getY(i)});
                }
            }
            renderTouchText();
            invalidate();
            return true;
        }

        private void renderTouchText() {
            if (touchTestText == null) {
                return;
            }
            StringBuilder sb = new StringBuilder("觸點：" + points.size());
            for (Map.Entry<Integer, float[]> entry : points.entrySet()) {
                sb.append(String.format(Locale.US, "\n#%d  x=%.0f  y=%.0f",
                        entry.getKey(), entry.getValue()[0], entry.getValue()[1]));
            }
            touchTestText.setText(sb.toString());
        }

        @Override
        protected void onDraw(Canvas canvas) {
            super.onDraw(canvas);
            paint.setColor(getColor(R.color.md_primary));
            for (float[] point : points.values()) {
                canvas.drawCircle(point[0], point[1], dp(36), paint);
                canvas.drawLine(point[0] - dp(48), point[1],
                        point[0] + dp(48), point[1], paint);
                canvas.drawLine(point[0], point[1] - dp(48),
                        point[0], point[1] + dp(48), paint);
            }
        }
    }

    // ---------- Tone generator ----------

    // Logarithmic slider: progress 0..1000 maps to 20Hz..20kHz, so the
    // low end (where hearing is most sensitive to steps) gets fine
    // control instead of the whole slider being treble.
    private double frequencyForProgress(int progress) {
        return 20.0 * Math.pow(1000.0, progress / 1000.0);
    }

    private int progressForFrequency(double frequency) {
        double clamped = Math.max(20.0, Math.min(20000.0, frequency));
        return (int) Math.round(1000.0 * Math.log(clamped / 20.0) / Math.log(1000.0));
    }

    private void setToneFrequency(double frequency) {
        toneFrequency = frequency;
        toneFreqSeek.setProgress(progressForFrequency(frequency));
        renderToneFrequency();
    }

    private void renderToneFrequency() {
        if (toneFreqText != null) {
            toneFreqText.setText(toneFrequency >= 1000
                    ? String.format(Locale.US, "%.2f kHz", toneFrequency / 1000.0)
                    : String.format(Locale.US, "%.0f Hz", toneFrequency));
        }
    }

    private void renderToneButton() {
        if (toneToggleButton != null) {
            toneToggleButton.setText(tonePlaying ? "停止" : "播放");
        }
    }

    private void startTone() {
        if (tonePlaying) {
            return;
        }
        tonePlaying = true;
        final int generation = ++toneGeneration;
        toneThread = new Thread(() -> {
            int sampleRate = 44100;
            int minBuffer = AudioTrack.getMinBufferSize(sampleRate,
                    AudioFormat.CHANNEL_OUT_MONO, AudioFormat.ENCODING_PCM_16BIT);
            if (minBuffer <= 0) {
                if (generation == toneGeneration) {
                    tonePlaying = false;
                }
                mainHandler.post(this::renderToneButton);
                return;
            }
            AudioTrack track = new AudioTrack.Builder()
                    .setAudioAttributes(new AudioAttributes.Builder()
                            .setUsage(AudioAttributes.USAGE_MEDIA)
                            .setContentType(AudioAttributes.CONTENT_TYPE_MUSIC)
                            .build())
                    .setAudioFormat(new AudioFormat.Builder()
                            .setSampleRate(sampleRate)
                            .setEncoding(AudioFormat.ENCODING_PCM_16BIT)
                            .setChannelMask(AudioFormat.CHANNEL_OUT_MONO)
                            .build())
                    .setBufferSizeInBytes(Math.max(minBuffer, 4096))
                    .setTransferMode(AudioTrack.MODE_STREAM)
                    .build();
            try {
                track.play();
                short[] buffer = new short[1024];
                double phase = 0.0;
                // Low fixed amplitude: a test tone must never blast.
                double amplitude = 0.15 * Short.MAX_VALUE;
                while (tonePlaying && generation == toneGeneration) {
                    double step = 2.0 * Math.PI * toneFrequency / sampleRate;
                    for (int i = 0; i < buffer.length; i++) {
                        buffer[i] = (short) (amplitude * Math.sin(phase));
                        phase += step;
                        if (phase > 2.0 * Math.PI) {
                            phase -= 2.0 * Math.PI;
                        }
                    }
                    if (track.write(buffer, 0, buffer.length) < 0) {
                        break;
                    }
                }
            } catch (Exception ignored) {
                // Audio route gone etc.: just stop quietly.
            } finally {
                if (generation == toneGeneration) {
                    tonePlaying = false;
                }
                try {
                    track.pause();
                    track.flush();
                    track.stop();
                } catch (Exception ignored) {
                }
                track.release();
                mainHandler.post(this::renderToneButton);
            }
        }, "kk-tone");
        toneThread.start();
    }

    private void stopTone() {
        // The generator thread checks this flag every chunk (~23ms)
        // and releases the AudioTrack itself; no join on the UI thread.
        toneGeneration++;
        tonePlaying = false;
        renderToneButton();
    }

    // ---------- Magnetometer ----------

    private void registerMagnet() {
        if (sensorManager == null || magneticSensor == null || magnetRegistered) {
            return;
        }
        magnetRegistered = sensorManager.registerListener(
                magnetListener, magneticSensor, SensorManager.SENSOR_DELAY_UI);
    }

    private void unregisterMagnet() {
        if (sensorManager != null && magnetRegistered) {
            sensorManager.unregisterListener(magnetListener);
        }
        magnetRegistered = false;
    }


    // ---------- Shared small UI builders (apps / storage / hardware) ----------

    private TextView uiText(LinearLayout parent, String text, int sp,
                            boolean variant, boolean bold) {
        TextView view = new TextView(this);
        view.setText(text);
        view.setTextSize(TypedValue.COMPLEX_UNIT_SP, sp);
        view.setTextColor(getColor(variant
                ? R.color.md_on_surface_variant : R.color.md_on_surface));
        if (bold) {
            view.setTypeface(null, Typeface.BOLD);
        }
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(8);
        view.setLayoutParams(params);
        parent.addView(view);
        return view;
    }

    private Button uiButton(LinearLayout parent, String text) {
        Button button = new Button(this);
        button.setText(text);
        button.setAllCaps(false);
        button.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
        button.setTextColor(getColor(R.color.md_on_primary));
        button.setBackgroundResource(R.drawable.bg_button_primary);
        button.setStateListAnimator(null);
        button.setMinHeight(dp(48));
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(12);
        button.setLayoutParams(params);
        parent.addView(button);
        return button;
    }

    /** addInfoRow variant that returns the row (for async updates). */
    private TextView uiRow(LinearLayout parent, String label, String value) {
        TextView row = new TextView(this);
        row.setText(label + "：" + value);
        row.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15);
        row.setTextColor(getColor(R.color.md_on_surface));
        row.setBackgroundResource(R.drawable.bg_device);
        int pad = dp(14);
        row.setPadding(pad, pad, pad, pad);
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT);
        params.topMargin = dp(8);
        row.setLayoutParams(params);
        parent.addView(row);
        return row;
    }

    private String orUnavailable(String value) {
        return (value == null || value.trim().isEmpty()) ? "未提供" : value;
    }

    private String dateTimeText(long millis) {
        if (millis <= 0) {
            return "未提供";
        }
        return new SimpleDateFormat("yyyy-MM-dd HH:mm",
                Locale.getDefault()).format(new Date(millis));
    }

    // ---------- Apps tool ----------

    // Without QUERY_ALL_PACKAGES (deliberately not requested: it is a
    // broad, Play-restricted permission), Android 11+ package
    // visibility means we see launcher apps (via the <queries>
    // element in the manifest), this app, and whatever else the
    // system exposes. The status line says exactly that instead of
    // pretending this is every package on the phone.
    private void buildAppsUi() {
        appsStatus = uiText(appsContainer, "載入緊…", 15, false, false);
        appsSearchInput = new EditText(this);
        appsSearchInput.setHint("搜尋 App 名或者 package 名");
        appsSearchInput.setInputType(InputType.TYPE_CLASS_TEXT);
        appsSearchInput.setSingleLine(true);
        appsSearchInput.setTextSize(TypedValue.COMPLEX_UNIT_SP, 16);
        appsSearchInput.setTextColor(getColor(R.color.md_on_surface));
        appsSearchInput.setHintTextColor(
                getColor(R.color.md_on_surface_variant));
        LinearLayout.LayoutParams searchParams =
                new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT,
                        LinearLayout.LayoutParams.WRAP_CONTENT);
        searchParams.topMargin = dp(12);
        appsSearchInput.setLayoutParams(searchParams);
        appsContainer.addView(appsSearchInput);
        appsSearchInput.addTextChangedListener(new TextWatcher() {
            @Override
            public void beforeTextChanged(CharSequence s, int a, int b,
                                          int c) {
            }

            @Override
            public void onTextChanged(CharSequence s, int a, int b,
                                      int c) {
                renderApps();
            }

            @Override
            public void afterTextChanged(Editable s) {
            }
        });
        LinearLayout toggles = new LinearLayout(this);
        toggles.setOrientation(LinearLayout.HORIZONTAL);
        LinearLayout.LayoutParams togglesParams =
                new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT,
                        LinearLayout.LayoutParams.WRAP_CONTENT);
        togglesParams.topMargin = dp(4);
        toggles.setLayoutParams(togglesParams);
        appsContainer.addView(toggles);
        appsSortButton = uiButton(toggles, "排序：名稱");
        appsFilterButton = uiButton(toggles, "顯示：全部");
        LinearLayout.LayoutParams half = new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f);
        half.topMargin = dp(8);
        appsSortButton.setLayoutParams(half);
        LinearLayout.LayoutParams half2 = new LinearLayout.LayoutParams(
                0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f);
        half2.topMargin = dp(8);
        half2.leftMargin = dp(8);
        appsFilterButton.setLayoutParams(half2);
        appsSortButton.setOnClickListener(v -> {
            appsSortBySize = !appsSortBySize;
            appsSortButton.setText(appsSortBySize
                    ? "排序：APK 大小" : "排序：名稱");
            renderApps();
        });
        appsFilterButton.setOnClickListener(v -> {
            appsFilter = (appsFilter + 1) % 3;
            appsFilterButton.setText(appsFilter == 1 ? "顯示：用戶 App"
                    : appsFilter == 2 ? "顯示：系統 App" : "顯示：全部");
            renderApps();
        });
        Button refresh = uiButton(appsContainer, "重新載入清單");
        refresh.setOnClickListener(v -> loadApps());
        appsRows = new LinearLayout(this);
        appsRows.setOrientation(LinearLayout.VERTICAL);
        appsContainer.addView(appsRows);
    }

    private void loadApps() {
        if (appsLoading) {
            return;
        }
        appsLoading = true;
        final int generation = ++appsLoadGeneration;
        appsStatus.setText("載入緊已安裝 App…");
        new Thread(() -> {
            List<AppEntry> loaded = new ArrayList<>();
            String error = null;
            try {
                PackageManager pm = getPackageManager();
                Map<String, PackageInfo> byPackage = new HashMap<>();
                Set<String> launcherPackages = new HashSet<>();
                Intent launcher = new Intent(Intent.ACTION_MAIN);
                launcher.addCategory(Intent.CATEGORY_LAUNCHER);
                for (ResolveInfo info : pm.queryIntentActivities(
                        launcher, 0)) {
                    if (info.activityInfo != null) {
                        launcherPackages.add(
                                info.activityInfo.packageName);
                    }
                }
                for (PackageInfo info : pm.getInstalledPackages(0)) {
                    byPackage.put(info.packageName, info);
                }
                for (String pkg : launcherPackages) {
                    if (!byPackage.containsKey(pkg)) {
                        try {
                            byPackage.put(pkg, pm.getPackageInfo(pkg, 0));
                        } catch (Exception ignored) {
                            // Vanished between query and lookup.
                        }
                    }
                }
                for (PackageInfo info : byPackage.values()) {
                    ApplicationInfo ai = info.applicationInfo;
                    if (ai == null) {
                        continue;
                    }
                    AppEntry entry = new AppEntry();
                    CharSequence label = ai.loadLabel(pm);
                    entry.label = label == null
                            ? info.packageName : label.toString();
                    entry.packageName = info.packageName;
                    entry.versionName = info.versionName;
                    entry.system = (ai.flags
                            & ApplicationInfo.FLAG_SYSTEM) != 0;
                    entry.hasLauncher =
                            launcherPackages.contains(info.packageName);
                    entry.apkBytes = apkTotalBytes(ai);
                    loaded.add(entry);
                }
            } catch (Exception e) {
                error = "讀唔到 App 清單：" + e.getMessage();
            }
            final List<AppEntry> result = loaded;
            final String failure = error;
            runOnUiThread(() -> {
                if (generation != appsLoadGeneration) {
                    return;
                }
                appsLoading = false;
                if (failure != null) {
                    appsStatus.setText(failure);
                    return;
                }
                appEntries.clear();
                appEntries.addAll(result);
                renderApps();
            });
        }, "kk-apps-load").start();
    }

    /** Base APK plus split APKs, from the files on disk. */
    private long apkTotalBytes(ApplicationInfo ai) {
        long total = 0;
        if (ai.sourceDir != null) {
            total += new File(ai.sourceDir).length();
        }
        if (ai.splitSourceDirs != null) {
            for (String split : ai.splitSourceDirs) {
                if (split != null) {
                    total += new File(split).length();
                }
            }
        }
        return total;
    }

    private void renderApps() {
        if (appsRows == null) {
            return;
        }
        String query = appsSearchInput == null ? ""
                : appsSearchInput.getText().toString().trim()
                        .toLowerCase(Locale.ROOT);
        List<AppEntry> shown = new ArrayList<>();
        int userCount = 0;
        int systemCount = 0;
        for (AppEntry entry : appEntries) {
            if (entry.system) {
                systemCount++;
            } else {
                userCount++;
            }
            if (appsFilter == 1 && entry.system) {
                continue;
            }
            if (appsFilter == 2 && !entry.system) {
                continue;
            }
            if (!query.isEmpty()
                    && !entry.label.toLowerCase(Locale.ROOT)
                            .contains(query)
                    && !entry.packageName.toLowerCase(Locale.ROOT)
                            .contains(query)) {
                continue;
            }
            shown.add(entry);
        }
        if (appsSortBySize) {
            Collections.sort(shown,
                    (a, b) -> Long.compare(b.apkBytes, a.apkBytes));
        } else {
            Collections.sort(shown, (a, b) -> a.label
                    .compareToIgnoreCase(b.label));
        }
        if (!appsLoading) {
            appsStatus.setText("顯示 " + shown.size() + " / "
                + appEntries.size() + " 個（用戶 " + userCount
                + "、系統 " + systemCount + "）\n"
                + "Android 11+ 私隱限制：呢個 App 冇攞「查看所有 App」"
                + "權限，只列到有圖示嘅 App 同系統容許睇到嘅，"
                + "背景系統元件可能唔會出現。撳一個 App 睇詳情。");
        }
        appsRows.removeAllViews();
        // Cap rendered rows: hundreds of heavyweight rows jank the
        // scroll; search/filter narrows the list instead.
        int cap = 300;
        int renderCount = Math.min(shown.size(), cap);
        for (int i = 0; i < renderCount; i++) {
            AppEntry entry = shown.get(i);
            TextView row = uiRow(appsRows, entry.label,
                    (entry.system ? "系統" : "用戶") + " · "
                            + formatBytes(entry.apkBytes)
                            + (entry.versionName == null ? ""
                                    : " · v" + entry.versionName)
                            + "\n" + entry.packageName);
            row.setClickable(true);
            row.setFocusable(true);
            final String pkg = entry.packageName;
            row.setOnClickListener(v -> showAppDetail(pkg));
        }
        if (shown.size() > cap) {
            uiText(appsRows, "仲有 " + (shown.size() - cap)
                    + " 個未顯示，用上面搜尋或者過濾收窄範圍。",
                    14, true, false);
        }
    }

    private static final String[] SENSITIVE_PERMISSIONS = {
            "ACCESS_FINE_LOCATION", "ACCESS_COARSE_LOCATION",
            "ACCESS_BACKGROUND_LOCATION", "CAMERA", "RECORD_AUDIO",
            "READ_CONTACTS", "WRITE_CONTACTS", "GET_ACCOUNTS",
            "READ_SMS", "SEND_SMS", "RECEIVE_SMS", "READ_CALL_LOG",
            "WRITE_CALL_LOG", "CALL_PHONE", "READ_PHONE_STATE",
            "READ_PHONE_NUMBERS", "PROCESS_OUTGOING_CALLS",
            "READ_EXTERNAL_STORAGE", "WRITE_EXTERNAL_STORAGE",
            "READ_MEDIA_IMAGES", "READ_MEDIA_VIDEO",
            "READ_MEDIA_AUDIO", "MANAGE_EXTERNAL_STORAGE",
            "BODY_SENSORS", "ACTIVITY_RECOGNITION",
            "BLUETOOTH_CONNECT", "BLUETOOTH_SCAN",
            "BLUETOOTH_ADVERTISE", "READ_CALENDAR", "WRITE_CALENDAR",
            "SYSTEM_ALERT_WINDOW", "REQUEST_INSTALL_PACKAGES",
            "QUERY_ALL_PACKAGES", "ACCESS_MEDIA_LOCATION"};

    private boolean isSensitivePermission(String permission) {
        String shortName = permission.substring(
                permission.lastIndexOf('.') + 1);
        for (String sensitive : SENSITIVE_PERMISSIONS) {
            if (sensitive.equals(shortName)) {
                return true;
            }
        }
        return false;
    }

    private void showAppDetail(String packageName) {
        Toast.makeText(this, "讀取緊詳情…", Toast.LENGTH_SHORT).show();
        new Thread(() -> {
            String title;
            String body;
            try {
                PackageManager pm = getPackageManager();
                int flags = PackageManager.GET_PERMISSIONS
                        | PackageManager.GET_ACTIVITIES
                        | PackageManager.GET_SERVICES
                        | PackageManager.GET_RECEIVERS
                        | PackageManager.GET_PROVIDERS;
                PackageInfo info = pm.getPackageInfo(packageName, flags);
                ApplicationInfo ai = info.applicationInfo;
                CharSequence label = ai == null ? null : ai.loadLabel(pm);
                title = label == null ? packageName : label.toString();
                body = buildAppDetailText(pm, info);
            } catch (Exception e) {
                title = packageName;
                body = "讀唔到詳情（可能已經解除安裝）："
                        + e.getMessage();
            }
            final String dialogTitle = title;
            final String dialogBody = body;
            runOnUiThread(() -> {
                if (isFinishing() || isDestroyed()) {
                    return;
                }
                LinearLayout layout = new LinearLayout(this);
                layout.setOrientation(LinearLayout.VERTICAL);
                int pad = dp(20);
                layout.setPadding(pad, pad, pad, pad);
                ScrollView scroll = new ScrollView(this);
                TextView text = new TextView(this);
                text.setText(dialogBody);
                text.setTextSize(TypedValue.COMPLEX_UNIT_SP, 14);
                text.setTextColor(getColor(R.color.md_on_surface));
                text.setTextIsSelectable(true);
                scroll.addView(text);
                layout.addView(scroll, new LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.MATCH_PARENT, dp(380)));
                LinearLayout actions = new LinearLayout(this);
                actions.setOrientation(LinearLayout.HORIZONTAL);
                layout.addView(actions);
                AlertDialog dialog = new AlertDialog.Builder(this)
                        .setTitle(dialogTitle)
                        .setView(layout)
                        .create();
                Button export = uiButton(actions, "導出 APK");
                Button settings = uiButton(actions, "設定");
                Button uninstall = uiButton(actions, "解除安裝");
                Button close = uiButton(actions, "關閉");
                for (Button b : new Button[]{export, settings,
                        uninstall, close}) {
                    LinearLayout.LayoutParams p =
                            new LinearLayout.LayoutParams(0,
                                    LinearLayout.LayoutParams.WRAP_CONTENT,
                                    1f);
                    p.topMargin = dp(12);
                    p.leftMargin = dp(4);
                    p.rightMargin = dp(4);
                    b.setLayoutParams(p);
                    b.setTextSize(TypedValue.COMPLEX_UNIT_SP, 13);
                }
                export.setOnClickListener(v -> exportApk(packageName));
                settings.setOnClickListener(v -> {
                    try {
                        Intent intent = new Intent(
                                Settings.ACTION_APPLICATION_DETAILS_SETTINGS,
                                Uri.parse("package:" + packageName));
                        dialog.dismiss();
                        startActivity(intent);
                    } catch (Exception e) {
                        Toast.makeText(this, "開唔到應用程式設定",
                                Toast.LENGTH_SHORT).show();
                    }
                });
                uninstall.setOnClickListener(v -> {
                    try {
                        Intent intent = new Intent(Intent.ACTION_DELETE,
                                Uri.parse("package:" + packageName));
                        dialog.dismiss();
                        startActivity(intent);
                    } catch (Exception e) {
                        Toast.makeText(this, "開唔到解除安裝畫面",
                                Toast.LENGTH_SHORT).show();
                    }
                });
                close.setOnClickListener(v -> dialog.dismiss());
                dialog.show();
            });
        }, "kk-app-detail").start();
    }

    private String buildAppDetailText(PackageManager pm, PackageInfo info) {
        ApplicationInfo ai = info.applicationInfo;
        StringBuilder sb = new StringBuilder();
        sb.append("Package：").append(info.packageName).append('\n');
        long versionCode = Build.VERSION.SDK_INT >= 28
                ? info.getLongVersionCode() : info.versionCode;
        sb.append("版本：").append(orUnavailable(info.versionName))
                .append("（code ").append(versionCode)
                .append("）\n");
        if (ai != null) {
            sb.append("類型：").append((ai.flags
                    & ApplicationInfo.FLAG_SYSTEM) != 0
                    ? "系統 App" : "用戶 App").append('\n');
            sb.append("minSdk：").append(ai.minSdkVersion)
                    .append("　targetSdk：").append(ai.targetSdkVersion)
                    .append('\n');
            sb.append("APK 大小：").append(formatBytes(apkTotalBytes(ai)));
            if (ai.splitSourceDirs != null
                    && ai.splitSourceDirs.length > 0) {
                sb.append("（base + ").append(ai.splitSourceDirs.length)
                        .append(" 個 split APK；導出會逐個檔案出，"
                                + "單獨 base 未必裝得返）");
            }
            sb.append('\n');
            sb.append("安裝路徑：").append(orUnavailable(ai.sourceDir))
                    .append('\n');
            sb.append("數據目錄：").append(orUnavailable(ai.dataDir))
                    .append('\n');
            sb.append("Native libs：").append(nativeLibsText(ai))
                    .append('\n');
        }
        String installer = null;
        try {
            if (Build.VERSION.SDK_INT >= 30) {
                installer = pm.getInstallSourceInfo(info.packageName)
                        .getInstallingPackageName();
            } else {
                installer = pm.getInstallerPackageName(info.packageName);
            }
        } catch (Exception ignored) {
            installer = null;
        }
        sb.append("安裝來源：").append(orUnavailable(installer))
                .append('\n');
        sb.append("首次安裝：").append(dateTimeText(info.firstInstallTime))
                .append('\n');
        sb.append("最後更新：").append(dateTimeText(info.lastUpdateTime))
                .append('\n');
        sb.append("元件：Activity ").append(countOf(info.activities))
                .append("、Service ").append(countOf(info.services))
                .append("、Receiver ").append(countOf(info.receivers))
                .append("、Provider ").append(countOf(info.providers))
                .append('\n');
        String[] permissions = info.requestedPermissions;
        int[] permissionFlags = info.requestedPermissionsFlags;
        int sensitiveGranted = 0;
        int sensitiveTotal = 0;
        StringBuilder permText = new StringBuilder();
        if (permissions != null) {
            for (int i = 0; i < permissions.length; i++) {
                boolean granted = permissionFlags != null
                        && i < permissionFlags.length
                        && (permissionFlags[i] & PackageInfo
                                .REQUESTED_PERMISSION_GRANTED) != 0;
                boolean sensitive =
                        isSensitivePermission(permissions[i]);
                if (sensitive) {
                    sensitiveTotal++;
                    if (granted) {
                        sensitiveGranted++;
                    }
                }
                permText.append(sensitive ? "⚠ " : "· ")
                        .append(permissions[i].substring(
                                permissions[i].lastIndexOf('.') + 1))
                        .append(granted ? "（已授權）" : "（未授權）")
                        .append('\n');
            }
        }
        sb.append("\n權限（共 ").append(permissions == null
                ? 0 : permissions.length)
                .append(" 個，⚠ 敏感 ").append(sensitiveTotal)
                .append(" 個、其中已授權 ").append(sensitiveGranted)
                .append(" 個）：\n");
        sb.append(permText.length() == 0 ? "冇宣告權限\n" : permText);
        return sb.toString();
    }

    private int countOf(Object[] array) {
        return array == null ? 0 : array.length;
    }

    private String nativeLibsText(ApplicationInfo ai) {
        if (ai.nativeLibraryDir == null) {
            return "未提供";
        }
        File dir = new File(ai.nativeLibraryDir);
        String[] names = dir.list();
        if (names == null || names.length == 0) {
            return "冇（" + ai.nativeLibraryDir + "）";
        }
        Arrays.sort(names);
        StringBuilder sb = new StringBuilder();
        sb.append(names.length).append(" 個：");
        int shown = Math.min(names.length, 20);
        for (int i = 0; i < shown; i++) {
            if (i > 0) {
                sb.append("、");
            }
            sb.append(names[i]);
        }
        if (names.length > shown) {
            sb.append(" …");
        }
        return sb.toString();
    }

    /** Copy base (+split) APKs to Downloads/kk-tools. */
    private void exportApk(String packageName) {
        Toast.makeText(this, "導出緊 APK…", Toast.LENGTH_SHORT).show();
        new Thread(() -> {
            String result;
            try {
                PackageManager pm = getPackageManager();
                PackageInfo info = pm.getPackageInfo(packageName, 0);
                ApplicationInfo ai = info.applicationInfo;
                if (ai == null || ai.sourceDir == null) {
                    throw new IllegalStateException("搵唔到 APK 檔案");
                }
                String version = info.versionName == null ? ""
                        : "-" + info.versionName.replaceAll(
                                "[^A-Za-z0-9._-]", "_");
                List<String> written = new ArrayList<>();
                written.add(copyApkFile(new File(ai.sourceDir),
                        packageName + version + ".apk"));
                if (ai.splitSourceDirs != null) {
                    for (int i = 0; i < ai.splitSourceDirs.length; i++) {
                        String splitName = ai.splitNames != null
                                && i < ai.splitNames.length
                                && ai.splitNames[i] != null
                                ? ai.splitNames[i].replaceAll(
                                        "[^A-Za-z0-9._-]", "_")
                                : "split" + i;
                        written.add(copyApkFile(
                                new File(ai.splitSourceDirs[i]),
                                packageName + version + "-"
                                        + splitName + ".apk"));
                    }
                }
                result = "已導出 " + written.size() + " 個檔案去 "
                        + written.get(0)
                        + (written.size() > 1
                                ? " 等（split App 要齊晒先裝得返）"
                                : "");
            } catch (Exception e) {
                result = "導出失敗：" + e.getMessage();
            }
            final String message = result;
            runOnUiThread(() -> {
                if (!isFinishing() && !isDestroyed()) {
                    Toast.makeText(this, message,
                            Toast.LENGTH_LONG).show();
                }
            });
        }, "kk-apk-export").start();
    }

    private String copyApkFile(File source, String name) throws Exception {
        String mime = "application/vnd.android.package-archive";
        if (Build.VERSION.SDK_INT >= 29) {
            ContentValues values = new ContentValues();
            values.put(MediaStore.Downloads.DISPLAY_NAME, name);
            values.put(MediaStore.Downloads.MIME_TYPE, mime);
            values.put(MediaStore.Downloads.RELATIVE_PATH,
                    Environment.DIRECTORY_DOWNLOADS + "/kk-tools");
            values.put(MediaStore.Downloads.IS_PENDING, 1);
            Uri uri = getContentResolver().insert(
                    MediaStore.Downloads.EXTERNAL_CONTENT_URI, values);
            if (uri == null) {
                throw new IllegalStateException("建立唔到下載檔案");
            }
            try {
                try (InputStream in = new FileInputStream(source);
                     OutputStream out =
                             getContentResolver().openOutputStream(uri)) {
                    if (out == null) {
                        throw new IllegalStateException("開唔到輸出檔案");
                    }
                    copyStream(in, out);
                }
                ContentValues done = new ContentValues();
                done.put(MediaStore.Downloads.IS_PENDING, 0);
                getContentResolver().update(uri, done, null, null);
            } catch (Exception e) {
                // Never leave a half-written APK in Downloads.
                try {
                    getContentResolver().delete(uri, null, null);
                } catch (Exception ignored) {
                }
                throw e;
            }
            return "下載/kk-tools/" + name;
        }
        File dir = getExternalFilesDir(Environment.DIRECTORY_DOWNLOADS);
        if (dir == null) {
            throw new IllegalStateException("儲存空間不可用");
        }
        File file = new File(dir, name);
        int suffix = 2;
        while (file.exists()) {
            int dot = name.lastIndexOf('.');
            file = new File(dir, name.substring(0, dot) + "-"
                    + suffix + name.substring(dot));
            suffix++;
        }
        try (InputStream in = new FileInputStream(source);
             OutputStream out = new FileOutputStream(file)) {
            copyStream(in, out);
        } catch (Exception e) {
            // Remove the partial copy we just created.
            file.delete();
            throw e;
        }
        return file.getAbsolutePath();
    }

    private void copyStream(InputStream in, OutputStream out)
            throws Exception {
        byte[] buffer = new byte[65536];
        int read;
        while ((read = in.read(buffer)) > 0) {
            out.write(buffer, 0, read);
        }
        out.flush();
    }

    // ---------- Storage analysis tool (read-only) ----------

    // MediaStore only: no MANAGE_EXTERNAL_STORAGE, never deletes
    // anything. Without the media read permissions the system only
    // exposes this app's own media, so the page explains and offers
    // the permission button instead of showing misleading totals.
    // "Documents/other" is limited to what MediaStore exposes;
    // other apps' documents need the system file picker and are
    // not counted. The status line states the scope.
    private void buildStorageAnalysisUi() {
        saStatus = uiText(storageAnalysisContainer, "載入緊…",
                15, false, false);
        saPermissionButton = uiButton(storageAnalysisContainer,
                "俾媒體讀取權限（睇其他 App 嘅相／片／歌）");
        saPermissionButton.setOnClickListener(v -> requestMediaPermissions());
        Button refresh = uiButton(storageAnalysisContainer, "重新掃描");
        refresh.setOnClickListener(v -> loadStorageAnalysis());
        saRows = new LinearLayout(this);
        saRows.setOrientation(LinearLayout.VERTICAL);
        storageAnalysisContainer.addView(saRows);
        uiText(storageAnalysisContainer, "重複檔案偵測", 17, false, true);
        uiText(storageAnalysisContainer,
                "先按大小分組，只對同大小嘅檔案核對內容：大檔案先"
                        + "抽樣（頭／中／尾）快速篩走唔同嘅，抽樣相同先計"
                        + "全檔 SHA-256 確認，所以報告嘅重複一定係全檔相同。"
                        + "唔會刪除任何檔案；可以隨時取消，離開呢頁會自動停止。",
                14, true, false);
        saDupButton = uiButton(storageAnalysisContainer, "開始偵測重複檔案");
        saDupButton.setOnClickListener(v -> startDuplicateScan());
        saDupCancelButton = uiButton(storageAnalysisContainer, "取消偵測");
        saDupCancelButton.setVisibility(View.GONE);
        saDupCancelButton.setOnClickListener(v -> {
            dupScanCancelled = true;
            saDupStatus.setText("取消緊…");
        });
        saDupStatus = uiText(storageAnalysisContainer, "", 14, true, false);
        saDupRows = new LinearLayout(this);
        saDupRows.setOrientation(LinearLayout.VERTICAL);
        storageAnalysisContainer.addView(saDupRows);
    }

    private boolean hasFullMediaPermission() {
        if (Build.VERSION.SDK_INT >= 33) {
            return checkSelfPermission(Manifest.permission.READ_MEDIA_IMAGES)
                            == PackageManager.PERMISSION_GRANTED
                    && checkSelfPermission(Manifest.permission.READ_MEDIA_VIDEO)
                            == PackageManager.PERMISSION_GRANTED
                    && checkSelfPermission(Manifest.permission.READ_MEDIA_AUDIO)
                            == PackageManager.PERMISSION_GRANTED;
        }
        return checkSelfPermission(
                Manifest.permission.READ_EXTERNAL_STORAGE)
                == PackageManager.PERMISSION_GRANTED;
    }

    // Android 14+ lets the user grant access to selected
    // photos/videos only (READ_MEDIA_VISUAL_USER_SELECTED)
    // instead of the full library. That is a real grant with a
    // narrower scope, not a denial: MediaStore then returns
    // just the selected items, and asking again reopens the
    // picker so the user can widen the selection.
    private boolean hasLimitedMediaPermission() {
        return Build.VERSION.SDK_INT >= 34
                && !hasFullMediaPermission()
                && checkSelfPermission(
                        Manifest.permission
                                .READ_MEDIA_VISUAL_USER_SELECTED)
                        == PackageManager.PERMISSION_GRANTED;
    }

    private int mediaPermissionState() {
        if (hasFullMediaPermission()) {
            return 2;
        }
        return hasLimitedMediaPermission() ? 1 : 0;
    }

    private void requestMediaPermissions() {
        if (Build.VERSION.SDK_INT >= 34) {
            // Include the selected-photos permission in the
            // request, as Android 14 requires, so the system
            // offers "select photos" alongside full access.
            requestPermissions(new String[]{
                    Manifest.permission.READ_MEDIA_IMAGES,
                    Manifest.permission.READ_MEDIA_VIDEO,
                    Manifest.permission.READ_MEDIA_AUDIO,
                    Manifest.permission
                            .READ_MEDIA_VISUAL_USER_SELECTED},
                    REQ_MEDIA);
        } else if (Build.VERSION.SDK_INT >= 33) {
            requestPermissions(new String[]{
                    Manifest.permission.READ_MEDIA_IMAGES,
                    Manifest.permission.READ_MEDIA_VIDEO,
                    Manifest.permission.READ_MEDIA_AUDIO}, REQ_MEDIA);
        } else {
            requestPermissions(new String[]{
                    Manifest.permission.READ_EXTERNAL_STORAGE}, REQ_MEDIA);
        }
    }

    private void loadStorageAnalysis() {
        if (saLoading) {
            return;
        }
        cancelDuplicateScan();
        saLoading = true;
        final int generation = ++saLoadGeneration;
        saStatus.setText("掃描緊 MediaStore…");
        new Thread(() -> {
            List<MediaEntry> loaded = new ArrayList<>();
            String error = null;
            try {
                Uri uri = MediaStore.Files.getContentUri("external");
                String[] projection = {
                        MediaStore.Files.FileColumns._ID,
                        MediaStore.Files.FileColumns.DISPLAY_NAME,
                        MediaStore.Files.FileColumns.SIZE,
                        MediaStore.Files.FileColumns.MIME_TYPE,
                        MediaStore.Files.FileColumns.DATE_MODIFIED,
                        MediaStore.Files.FileColumns.MEDIA_TYPE};
                try (Cursor cursor = getContentResolver().query(
                        uri, projection, null, null, null)) {
                    if (cursor != null) {
                        int idCol = cursor.getColumnIndexOrThrow(
                                MediaStore.Files.FileColumns._ID);
                        int nameCol = cursor.getColumnIndexOrThrow(
                                MediaStore.Files.FileColumns.DISPLAY_NAME);
                        int sizeCol = cursor.getColumnIndexOrThrow(
                                MediaStore.Files.FileColumns.SIZE);
                        int mimeCol = cursor.getColumnIndexOrThrow(
                                MediaStore.Files.FileColumns.MIME_TYPE);
                        int dateCol = cursor.getColumnIndexOrThrow(
                                MediaStore.Files.FileColumns.DATE_MODIFIED);
                        int typeCol = cursor.getColumnIndexOrThrow(
                                MediaStore.Files.FileColumns.MEDIA_TYPE);
                        while (cursor.moveToNext()) {
                            MediaEntry entry = new MediaEntry();
                            entry.id = cursor.getLong(idCol);
                            entry.name = cursor.getString(nameCol);
                            entry.size = cursor.isNull(sizeCol)
                                    ? 0 : cursor.getLong(sizeCol);
                            entry.mime = cursor.getString(mimeCol);
                            entry.modifiedSec = cursor.isNull(dateCol)
                                    ? 0 : cursor.getLong(dateCol);
                            entry.mediaType = cursor.isNull(typeCol)
                                    ? 0 : cursor.getInt(typeCol);
                            if (entry.name != null
                                    && !entry.name.isEmpty()) {
                                loaded.add(entry);
                            }
                        }
                    }
                }
            } catch (Exception e) {
                error = "掃描失敗：" + e.getMessage();
            }
            final List<MediaEntry> result = loaded;
            final String failure = error;
            runOnUiThread(() -> {
                if (generation != saLoadGeneration) {
                    return;
                }
                saLoading = false;
                if (failure != null) {
                    saStatus.setText(failure);
                    return;
                }
                mediaEntries.clear();
                mediaEntries.addAll(result);
                saHasLoaded = true;
                saLastLoadMs = System.currentTimeMillis();
                saLastPermissionState = mediaPermissionState();
                // Deliberately keep saDupRows / saDupStatus: a
                // rescan must not wipe duplicate-scan results
                // the user already waited for.
                renderStorageAnalysis();
            });
        }, "kk-storage-scan").start();
    }

    private String mediaCategory(MediaEntry entry) {
        switch (entry.mediaType) {
            case MediaStore.Files.FileColumns.MEDIA_TYPE_IMAGE:
                return "圖片";
            case MediaStore.Files.FileColumns.MEDIA_TYPE_VIDEO:
                return "影片";
            case MediaStore.Files.FileColumns.MEDIA_TYPE_AUDIO:
                return "音訊";
            case MediaStore.Files.FileColumns.MEDIA_TYPE_DOCUMENT:
                return "文件";
            default:
                break;
        }
        String mime = entry.mime == null ? "" : entry.mime;
        if (mime.startsWith("image/")) {
            return "圖片";
        }
        if (mime.startsWith("video/")) {
            return "影片";
        }
        if (mime.startsWith("audio/")) {
            return "音訊";
        }
        if (mime.startsWith("application/pdf")
                || mime.startsWith("text/")
                || mime.contains("document")
                || mime.contains("spreadsheet")
                || mime.contains("presentation")) {
            return "文件";
        }
        return "其他";
    }

    private void renderStorageAnalysis() {
        if (saRows == null) {
            return;
        }
        int permissionState = mediaPermissionState();
        boolean permitted = permissionState == 2;
        boolean limited = permissionState == 1;
        saPermissionButton.setVisibility(permitted
                ? View.GONE : View.VISIBLE);
        saPermissionButton.setText(limited
                ? "擴大相片／影片存取範圍（而家只揀咗部分）"
                : "俾媒體讀取權限（睇其他 App 嘅相／片／歌）");
        long totalBytes = 0;
        Map<String, long[]> categories = new TreeMap<>();
        for (MediaEntry entry : mediaEntries) {
            totalBytes += Math.max(0, entry.size);
            long[] agg = categories.get(mediaCategory(entry));
            if (agg == null) {
                agg = new long[2];
                categories.put(mediaCategory(entry), agg);
            }
            agg[0]++;
            agg[1] += Math.max(0, entry.size);
        }
        if (!saLoading) {
            saStatus.setText("MediaStore 睇到 " + mediaEntries.size()
                + " 個檔案，共 " + formatBytes(totalBytes) + "。\n"
                + (permitted
                        ? "範圍：相／片／歌齊全；文件／其他只計 "
                                + "MediaStore 容許睇到嘅（其他 App 嘅文件"
                                + "系統唔俾直接列出），唔等於全機用量。"
                        : limited
                                ? "而家係部分存取：相／片只睇到你"
                                        + "揀咗嗰啲，數字唔代表全機。"
                                        + "撳上面個掣可以揀多啲，或者"
                                        + "俾齊權限睇晒成個媒體庫。"
                                : "未俾齊媒體權限，而家只睇到呢個 App 自己"
                                        + "同已授權類別嘅檔案，數字唔代表全機。"
                                        + "俾齊權限先睇到其他 App 嘅相／片／歌。")
                + "\n只讀分析，唔會刪除任何檔案。撳檔案可以開啟。");
        }
        saRows.removeAllViews();
        String[] order = {"圖片", "影片", "音訊", "文件", "其他"};
        for (String category : order) {
            long[] agg = categories.get(category);
            if (agg == null) {
                continue;
            }
            addUsageBar(saRows, category, agg[1],
                    Math.max(1, totalBytes));
            uiRow(saRows, category, agg[0] + " 個 · "
                    + formatBytes(agg[1]));
        }
        List<MediaEntry> largest = new ArrayList<>(mediaEntries);
        Collections.sort(largest,
                (a, b) -> Long.compare(b.size, a.size));
        uiText(saRows, "最大檔案（頭 50 個）", 17, false, true);
        int shown = Math.min(50, largest.size());
        for (int i = 0; i < shown; i++) {
            MediaEntry entry = largest.get(i);
            TextView row = uiRow(saRows, entry.name,
                    formatBytes(entry.size) + " · "
                            + mediaCategory(entry)
                            + (entry.mime == null ? ""
                                    : " · " + entry.mime)
                            + "\n" + (entry.modifiedSec > 0
                                    ? dateTimeText(
                                            entry.modifiedSec * 1000L)
                                    : "日期未提供"));
            row.setClickable(true);
            row.setFocusable(true);
            final MediaEntry tapped = entry;
            row.setOnClickListener(v -> openMediaEntry(tapped));
        }
        if (largest.isEmpty()) {
            uiText(saRows, "冇檔案（或者未俾權限）。", 14, true, false);
        }
    }

    private void openMediaEntry(MediaEntry entry) {
        try {
            Uri uri = ContentUris.withAppendedId(
                    MediaStore.Files.getContentUri("external"), entry.id);
            Intent intent = new Intent(Intent.ACTION_VIEW);
            intent.setDataAndType(uri,
                    entry.mime == null ? "*/*" : entry.mime);
            intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
            startActivity(intent);
        } catch (Exception e) {
            Toast.makeText(this, "開唔到呢個檔案（冇合適 App？）",
                    Toast.LENGTH_SHORT).show();
        }
    }

    private void cancelDuplicateScan() {
        if (dupScanning) {
            dupScanCancelled = true;
        }
    }

    private void startDuplicateScan() {
        if (dupScanning) {
            return;
        }
        if (mediaEntries.isEmpty()) {
            saDupStatus.setText("未有檔案數據，先重新掃描。");
            return;
        }
        // Only same-size files can be duplicates; hashing is
        // restricted to those candidates.
        Map<Long, List<MediaEntry>> bySize = new HashMap<>();
        for (MediaEntry entry : mediaEntries) {
            if (entry.size <= 0) {
                continue;
            }
            List<MediaEntry> group = bySize.get(entry.size);
            if (group == null) {
                group = new ArrayList<>();
                bySize.put(entry.size, group);
            }
            group.add(entry);
        }
        final List<MediaEntry> candidates = new ArrayList<>();
        for (List<MediaEntry> group : bySize.values()) {
            if (group.size() >= 2) {
                candidates.addAll(group);
            }
        }
        if (candidates.isEmpty()) {
            saDupStatus.setText("冇同大小嘅檔案，唔會有重複。");
            saDupRows.removeAllViews();
            return;
        }
        dupScanning = true;
        dupScanCancelled = false;
        saDupButton.setEnabled(false);
        saDupCancelButton.setVisibility(View.VISIBLE);
        saDupRows.removeAllViews();
        saDupStatus.setText("核對緊 0 / " + candidates.size()
                + " 個同大小檔案…");
        final List<MediaEntry> snapshot = candidates;
        new Thread(() -> {
            // Two-stage hashing. Same-size large files used to
            // be read end to end even when they were obviously
            // different videos, which made the scan crawl. Now
            // large files first get a sample hash (head/middle/
            // tail); only sample matches are read in full, and
            // a group is only reported when the full SHA-256
            // matches, so results stay exact.
            Map<String, List<MediaEntry>> byHash = new HashMap<>();
            int failed = 0;
            int done = 0;
            long lastProgressMs = 0;
            for (MediaEntry entry : snapshot) {
                if (dupScanCancelled) {
                    break;
                }
                boolean sampled = entry.size > DUP_SAMPLE_MIN_BYTES;
                String hash = sampled
                        ? sampleHashMediaEntry(entry)
                        : hashMediaEntry(entry);
                if (hash == null) {
                    if (!dupScanCancelled) {
                        failed++;
                    }
                } else {
                    String key = entry.size + ":"
                            + (sampled ? "s:" : "f:") + hash;
                    List<MediaEntry> group = byHash.get(key);
                    if (group == null) {
                        group = new ArrayList<>();
                        byHash.put(key, group);
                    }
                    group.add(entry);
                }
                done++;
                long now = System.currentTimeMillis();
                if (now - lastProgressMs > 250
                        || done == snapshot.size()) {
                    lastProgressMs = now;
                    final int progress = done;
                    runOnUiThread(() -> {
                        if (dupScanning) {
                            saDupStatus.setText("初步核對緊 "
                                    + progress + " / "
                                    + snapshot.size()
                                    + " 個同大小檔案…");
                        }
                    });
                }
            }
            if (!dupScanCancelled) {
                // Confirm sample matches with a full hash;
                // sample-only groups are never reported.
                List<List<MediaEntry>> sampleGroups =
                        new ArrayList<>();
                for (Map.Entry<String, List<MediaEntry>> e
                        : byHash.entrySet()) {
                    if (e.getKey().contains(":s:")
                            && e.getValue().size() >= 2) {
                        sampleGroups.add(e.getValue());
                    }
                }
                int confirmTotal = 0;
                for (List<MediaEntry> g : sampleGroups) {
                    confirmTotal += g.size();
                }
                int confirmed = 0;
                for (List<MediaEntry> group : sampleGroups) {
                    for (MediaEntry entry : group) {
                        if (dupScanCancelled) {
                            break;
                        }
                        String hash = hashMediaEntry(entry);
                        if (hash == null) {
                            if (!dupScanCancelled) {
                                failed++;
                            }
                        } else {
                            String key = entry.size + ":f:" + hash;
                            List<MediaEntry> full = byHash.get(key);
                            if (full == null) {
                                full = new ArrayList<>();
                                byHash.put(key, full);
                            }
                            full.add(entry);
                        }
                        confirmed++;
                        long now = System.currentTimeMillis();
                        if (now - lastProgressMs > 250
                                || confirmed == confirmTotal) {
                            lastProgressMs = now;
                            final int progress = confirmed;
                            final int total = confirmTotal;
                            runOnUiThread(() -> {
                                if (dupScanning) {
                                    saDupStatus.setText(
                                            "深入核對緊 " + progress
                                                    + " / " + total
                                                    + " 個疑似重複"
                                                    + "大檔案（全檔"
                                                    + " SHA-256）…");
                                }
                            });
                        }
                    }
                    if (dupScanCancelled) {
                        break;
                    }
                }
            }
            // Drop every sample-stage group: only full-hash
            // groups (small files, and confirmed large ones)
            // may be reported below.
            byHash.keySet().removeIf(k -> k.contains(":s:"));
            final boolean cancelled = dupScanCancelled;
            List<List<MediaEntry>> groups = new ArrayList<>();
            long wasted = 0;
            for (List<MediaEntry> group : byHash.values()) {
                if (group.size() >= 2) {
                    groups.add(group);
                    wasted += group.get(0).size * (group.size() - 1L);
                }
            }
            Collections.sort(groups, (a, b) -> Long.compare(
                    b.get(0).size * (b.size() - 1L),
                    a.get(0).size * (a.size() - 1L)));
            final List<List<MediaEntry>> resultGroups = groups;
            final long wastedBytes = wasted;
            final int failedCount = failed;
            runOnUiThread(() -> {
                dupScanning = false;
                dupScanCancelled = false;
                if (saDupButton == null) {
                    return;
                }
                saDupButton.setEnabled(true);
                saDupCancelButton.setVisibility(View.GONE);
                if (cancelled) {
                    saDupStatus.setText("已取消偵測，結果唔完整，"
                            + "冇顯示。");
                    saDupRows.removeAllViews();
                    return;
                }
                saDupStatus.setText("偵測完成：" + resultGroups.size()
                        + " 組重複，浪費約 " + formatBytes(wastedBytes)
                        + (failedCount > 0
                                ? "（" + failedCount
                                        + " 個檔案讀唔到，已略過）"
                                : "")
                        + "。只係報告，唔會自動刪除；"
                        + "要刪請自己去相簿／檔案管理刪。");
                saDupRows.removeAllViews();
                int groupCap = Math.min(resultGroups.size(), 100);
                for (int i = 0; i < groupCap; i++) {
                    List<MediaEntry> group = resultGroups.get(i);
                    StringBuilder names = new StringBuilder();
                    int nameCap = Math.min(group.size(), 20);
                    for (int j = 0; j < nameCap; j++) {
                        if (j > 0) {
                            names.append('\n');
                        }
                        names.append("· ").append(group.get(j).name);
                    }
                    if (group.size() > nameCap) {
                        names.append("\n· …仲有 ")
                                .append(group.size() - nameCap)
                                .append(" 個");
                    }
                    TextView row = uiRow(saDupRows,
                            "重複 " + group.size() + " 份 × "
                                    + formatBytes(group.get(0).size),
                            "浪費 " + formatBytes(group.get(0).size
                                    * (group.size() - 1L))
                                    + "\n" + names);
                    final MediaEntry first = group.get(0);
                    row.setClickable(true);
                    row.setFocusable(true);
                    row.setOnClickListener(
                            v -> openMediaEntry(first));
                }
                if (resultGroups.size() > groupCap) {
                    uiText(saDupRows, "仲有 "
                            + (resultGroups.size() - groupCap)
                            + " 組未顯示。", 14, true, false);
                }
            });
        }, "kk-dup-scan").start();
    }

    // Files larger than this get a sample hash first in the
    // duplicate scan; smaller ones are hashed in full at once.
    private static final long DUP_SAMPLE_MIN_BYTES =
            8L * 1024 * 1024;

    /**
     * SHA-256 of three 64 KB samples (head, middle, tail) of a
     * MediaStore item, or null if unreadable/cancelled. Only a
     * screening step: matches still need a full hash.
     */
    private String sampleHashMediaEntry(MediaEntry entry) {
        Uri uri = ContentUris.withAppendedId(
                MediaStore.Files.getContentUri("external"), entry.id);
        long chunk = 65536L;
        long[] offsets = {0L,
                Math.max(0L, entry.size / 2 - chunk / 2),
                Math.max(0L, entry.size - chunk)};
        try (InputStream in = getContentResolver().openInputStream(uri)) {
            if (in == null) {
                return null;
            }
            MessageDigest digest = MessageDigest.getInstance("SHA-256");
            byte[] buffer = new byte[(int) chunk];
            long position = 0;
            for (long offset : offsets) {
                if (dupScanCancelled) {
                    return null;
                }
                // Skip forward to the sample; offsets ascend.
                long toSkip = offset - position;
                while (toSkip > 0) {
                    long skipped = in.skip(toSkip);
                    if (skipped <= 0) {
                        int read = in.read(buffer, 0,
                                (int) Math.min(buffer.length, toSkip));
                        if (read <= 0) {
                            return null;
                        }
                        skipped = read;
                    }
                    toSkip -= skipped;
                    position += skipped;
                    if (dupScanCancelled) {
                        return null;
                    }
                }
                int filled = 0;
                while (filled < buffer.length) {
                    int read = in.read(buffer, filled,
                            buffer.length - filled);
                    if (read <= 0) {
                        break;
                    }
                    filled += read;
                    if (dupScanCancelled) {
                        return null;
                    }
                }
                if (filled == 0) {
                    return null;
                }
                digest.update(buffer, 0, filled);
                position += filled;
            }
            StringBuilder hex = new StringBuilder();
            for (byte b : digest.digest()) {
                hex.append(String.format(Locale.US, "%02x", b));
            }
            return hex.toString();
        } catch (Exception e) {
            return null;
        }
    }

    /** SHA-256 of a MediaStore item, or null if unreadable/cancelled. */
    private String hashMediaEntry(MediaEntry entry) {
        Uri uri = ContentUris.withAppendedId(
                MediaStore.Files.getContentUri("external"), entry.id);
        try (InputStream in = getContentResolver().openInputStream(uri)) {
            if (in == null) {
                return null;
            }
            MessageDigest digest = MessageDigest.getInstance("SHA-256");
            byte[] buffer = new byte[65536];
            int read;
            while ((read = in.read(buffer)) > 0) {
                if (dupScanCancelled) {
                    return null;
                }
                digest.update(buffer, 0, read);
            }
            StringBuilder hex = new StringBuilder();
            for (byte b : digest.digest()) {
                hex.append(String.format(Locale.US, "%02x", b));
            }
            return hex.toString();
        } catch (Exception e) {
            return null;
        }
    }

    // ---------- Hardware detail tool ----------

    // Every probe is best-effort: anything the system does not
    // expose (or needs a permission this app does not hold) shows
    // 「未提供」instead of failing the page.
    private void renderHardware() {
        hardwareContainer.removeAllViews();
        Button refresh = uiButton(hardwareContainer, "重新讀取");
        refresh.setOnClickListener(v -> renderHardware());

        uiText(hardwareContainer, "處理器", 17, false, true);
        int cores = Runtime.getRuntime().availableProcessors();
        uiRow(hardwareContainer, "CPU 核心", cores + " 核");
        if (Build.VERSION.SDK_INT >= 31) {
            uiRow(hardwareContainer, "SoC",
                    orUnavailable(Build.SOC_MANUFACTURER) + " "
                            + orUnavailable(Build.SOC_MODEL));
        } else {
            uiRow(hardwareContainer, "SoC",
                    "未提供（Android 12 以下唔公開）");
        }
        uiRow(hardwareContainer, "硬件平台",
                orUnavailable(Build.HARDWARE) + " / "
                        + orUnavailable(Build.BOARD));
        uiRow(hardwareContainer, "CPU ABI",
                Build.SUPPORTED_ABIS == null ? "未提供"
                        : String.join(", ", Build.SUPPORTED_ABIS));
        StringBuilder freq = new StringBuilder();
        for (int i = 0; i < cores; i++) {
            long cur = readCpuFreqKhz(i, "scaling_cur_freq");
            long max = readCpuFreqKhz(i, "cpuinfo_max_freq");
            if (i > 0) {
                freq.append('\n');
            }
            freq.append("cpu").append(i).append("：")
                    .append(cur > 0 ? freqText(cur) : "未提供");
            if (max > 0) {
                freq.append("（最高 ").append(freqText(max))
                        .append("）");
            }
        }
        uiRow(hardwareContainer, "各核心頻率", freq.toString());
        ActivityManager am = getSystemService(ActivityManager.class);
        if (am != null) {
            ActivityManager.MemoryInfo memory =
                    new ActivityManager.MemoryInfo();
            am.getMemoryInfo(memory);
            uiRow(hardwareContainer, "RAM 總量",
                    formatBytes(memory.totalMem));
        }

        uiText(hardwareContainer, "圖形處理器", 17, false, true);
        hardwareGpuRow = uiRow(hardwareContainer, "GPU",
                hardwareGpuText == null ? "讀取緊…" : hardwareGpuText);
        if (hardwareGpuText == null) {
            probeGpu();
        }

        uiText(hardwareContainer, "螢幕", 17, false, true);
        renderDisplayRows();

        uiText(hardwareContainer, "相機", 17, false, true);
        renderCameraRows();

        uiText(hardwareContainer, "流動網絡 / SIM", 17, false, true);
        renderTelephonyRows();

        uiText(hardwareContainer, "系統", 17, false, true);
        uiRow(hardwareContainer, "裝置",
                Build.MANUFACTURER + " " + Build.MODEL
                        + "（" + orUnavailable(Build.DEVICE) + "）");
        uiRow(hardwareContainer, "Android",
                Build.VERSION.RELEASE + "（API "
                        + Build.VERSION.SDK_INT + "）");
        uiRow(hardwareContainer, "安全更新",
                Build.VERSION.SDK_INT >= 23
                        ? orUnavailable(Build.VERSION.SECURITY_PATCH)
                        : "未提供");
        uiRow(hardwareContainer, "核心版本",
                orUnavailable(System.getProperty("os.version")));
        uiRow(hardwareContainer, "Build 指紋",
                orUnavailable(Build.FINGERPRINT));
        uiRow(hardwareContainer, "Bootloader",
                orUnavailable(Build.BOOTLOADER));
        uiRow(hardwareContainer, "基頻版本",
                orUnavailable(Build.getRadioVersion()));
        long uptimeMs = SystemClock.elapsedRealtime();
        long days = uptimeMs / 86400000L;
        long hours = (uptimeMs / 3600000L) % 24;
        long minutes = (uptimeMs / 60000L) % 60;
        uiRow(hardwareContainer, "開機時長",
                (days > 0 ? days + " 日 " : "") + hours + " 小時 "
                        + minutes + " 分鐘");
        if (Build.VERSION.SDK_INT >= 29) {
            PowerManager pm = getSystemService(PowerManager.class);
            uiRow(hardwareContainer, "熱狀態",
                    pm == null ? "未提供"
                            : thermalText(pm.getCurrentThermalStatus()));
        } else {
            uiRow(hardwareContainer, "熱狀態",
                    "未提供（Android 10 以下唔公開）");
        }
        final String androidId = Settings.Secure.getString(
                getContentResolver(), Settings.Secure.ANDROID_ID);
        uiRow(hardwareContainer, "Android ID",
                orUnavailable(androidId)
                        + "\n（每個 App 簽名＋用戶唔同，唔係 IMEI）");
        Button copyId = uiButton(hardwareContainer, "複製 Android ID");
        copyId.setEnabled(androidId != null && !androidId.isEmpty());
        copyId.setOnClickListener(v -> {
            ClipboardManager clipboard =
                    getSystemService(ClipboardManager.class);
            if (clipboard != null) {
                clipboard.setPrimaryClip(
                        ClipData.newPlainText("Android ID", androidId));
                Toast.makeText(this, "已複製 Android ID",
                        Toast.LENGTH_SHORT).show();
            }
        });
    }

    private String thermalText(int status) {
        switch (status) {
            case PowerManager.THERMAL_STATUS_NONE:
                return "正常（冇過熱）";
            case PowerManager.THERMAL_STATUS_LIGHT:
                return "輕微發熱";
            case PowerManager.THERMAL_STATUS_MODERATE:
                return "中度發熱";
            case PowerManager.THERMAL_STATUS_SEVERE:
                return "嚴重發熱";
            case PowerManager.THERMAL_STATUS_CRITICAL:
                return "過熱（系統會降速）";
            case PowerManager.THERMAL_STATUS_EMERGENCY:
                return "過熱緊急（功能受限）";
            case PowerManager.THERMAL_STATUS_SHUTDOWN:
                return "過熱即將關機";
            default:
                return "未提供";
        }
    }

    private long readCpuFreqKhz(int cpu, String file) {
        File path = new File("/sys/devices/system/cpu/cpu" + cpu
                + "/cpufreq/" + file);
        try (BufferedReader reader = new BufferedReader(
                new InputStreamReader(new FileInputStream(path),
                        StandardCharsets.UTF_8))) {
            String line = reader.readLine();
            return line == null ? -1 : Long.parseLong(line.trim());
        } catch (Exception e) {
            // Many phones lock cpufreq down; that is expected.
            return -1;
        }
    }

    private String freqText(long khz) {
        if (khz >= 1000000) {
            return String.format(Locale.US, "%.2f GHz", khz / 1000000f);
        }
        return Math.round(khz / 1000f) + " MHz";
    }

    /** One-shot offscreen EGL probe for the GPU renderer string. */
    private void probeGpu() {
        new Thread(() -> {
            String result = gpuTextViaEgl();
            // Do not cache a failed probe: leaving the cache
            // empty lets 重新讀取 (renderHardware) retry instead
            // of showing 「未提供」forever.
            if (!"未提供".equals(result)) {
                hardwareGpuText = result;
            }
            runOnUiThread(() -> {
                if (currentScreen == SCREEN_HARDWARE
                        && hardwareGpuRow != null) {
                    hardwareGpuRow.setText("GPU：" + result);
                }
            });
        }, "kk-gpu-probe").start();
    }

    private String gpuTextViaEgl() {
        EGLDisplay display = EGL14.EGL_NO_DISPLAY;
        EGLContext context = EGL14.EGL_NO_CONTEXT;
        EGLSurface surface = EGL14.EGL_NO_SURFACE;
        try {
            display = EGL14.eglGetDisplay(EGL14.EGL_DEFAULT_DISPLAY);
            if (display == EGL14.EGL_NO_DISPLAY) {
                return "未提供";
            }
            int[] version = new int[2];
            if (!EGL14.eglInitialize(display, version, 0, version, 1)) {
                return "未提供";
            }
            int[] configAttribs = {
                    EGL14.EGL_RENDERABLE_TYPE, EGL14.EGL_OPENGL_ES2_BIT,
                    EGL14.EGL_SURFACE_TYPE, EGL14.EGL_PBUFFER_BIT,
                    EGL14.EGL_RED_SIZE, 8,
                    EGL14.EGL_GREEN_SIZE, 8,
                    EGL14.EGL_BLUE_SIZE, 8,
                    EGL14.EGL_ALPHA_SIZE, 8,
                    EGL14.EGL_NONE};
            EGLConfig[] configs = new EGLConfig[1];
            int[] numConfigs = new int[1];
            if (!EGL14.eglChooseConfig(display, configAttribs, 0,
                    configs, 0, 1, numConfigs, 0)
                    || numConfigs[0] == 0) {
                return "未提供";
            }
            int[] contextAttribs = {
                    EGL14.EGL_CONTEXT_CLIENT_VERSION, 2, EGL14.EGL_NONE};
            context = EGL14.eglCreateContext(display, configs[0],
                    EGL14.EGL_NO_CONTEXT, contextAttribs, 0);
            if (context == EGL14.EGL_NO_CONTEXT) {
                return "未提供";
            }
            int[] surfaceAttribs = {
                    EGL14.EGL_WIDTH, 1, EGL14.EGL_HEIGHT, 1,
                    EGL14.EGL_NONE};
            surface = EGL14.eglCreatePbufferSurface(display, configs[0],
                    surfaceAttribs, 0);
            if (surface == EGL14.EGL_NO_SURFACE) {
                return "未提供";
            }
            if (!EGL14.eglMakeCurrent(display, surface, surface,
                    context)) {
                return "未提供";
            }
            String renderer = GLES20.glGetString(GLES20.GL_RENDERER);
            String vendor = GLES20.glGetString(GLES20.GL_VENDOR);
            String glVersion = GLES20.glGetString(GLES20.GL_VERSION);
            if (renderer == null) {
                return "未提供";
            }
            return renderer
                    + (vendor == null ? "" : "\n廠商：" + vendor)
                    + (glVersion == null ? "" : "\n" + glVersion);
        } catch (Exception e) {
            return "未提供";
        } finally {
            try {
                if (display != EGL14.EGL_NO_DISPLAY) {
                    EGL14.eglMakeCurrent(display, EGL14.EGL_NO_SURFACE,
                            EGL14.EGL_NO_SURFACE, EGL14.EGL_NO_CONTEXT);
                    if (surface != EGL14.EGL_NO_SURFACE) {
                        EGL14.eglDestroySurface(display, surface);
                    }
                    if (context != EGL14.EGL_NO_CONTEXT) {
                        EGL14.eglDestroyContext(display, context);
                    }
                    EGL14.eglTerminate(display);
                }
            } catch (Exception ignored) {
            }
        }
    }

    private void renderDisplayRows() {
        try {
            Display display = getWindowManager().getDefaultDisplay();
            DisplayMetrics metrics = new DisplayMetrics();
            display.getRealMetrics(metrics);
            uiRow(hardwareContainer, "解像度",
                    metrics.widthPixels + " × " + metrics.heightPixels
                            + "，density " + metrics.densityDpi + " dpi");
            if (Build.VERSION.SDK_INT >= 23) {
                Display.Mode current = display.getMode();
                uiRow(hardwareContainer, "目前更新率",
                        current == null ? "未提供"
                                : String.format(Locale.US, "%.0f Hz",
                                        current.getRefreshRate()));
                Display.Mode[] modes = display.getSupportedModes();
                if (modes != null && modes.length > 0) {
                    StringBuilder sb = new StringBuilder();
                    for (Display.Mode mode : modes) {
                        if (sb.length() > 0) {
                            sb.append("、");
                        }
                        sb.append(mode.getPhysicalWidth()).append("×")
                                .append(mode.getPhysicalHeight())
                                .append(" @ ")
                                .append(String.format(Locale.US,
                                        "%.0f Hz",
                                        mode.getRefreshRate()));
                    }
                    uiRow(hardwareContainer, "支援模式", sb.toString());
                } else {
                    uiRow(hardwareContainer, "支援模式", "未提供");
                }
            } else {
                uiRow(hardwareContainer, "更新率",
                        String.format(Locale.US, "%.0f Hz",
                                display.getRefreshRate()));
            }
            if (Build.VERSION.SDK_INT >= 26) {
                Display.HdrCapabilities hdr =
                        display.getHdrCapabilities();
                int[] types = hdr == null
                        ? null : hdr.getSupportedHdrTypes();
                if (types == null || types.length == 0) {
                    uiRow(hardwareContainer, "HDR", "唔支援／未提供");
                } else {
                    StringBuilder sb = new StringBuilder();
                    for (int type : types) {
                        if (sb.length() > 0) {
                            sb.append("、");
                        }
                        sb.append(hdrTypeText(type));
                    }
                    uiRow(hardwareContainer, "HDR", sb.toString());
                }
            }
        } catch (Exception e) {
            uiRow(hardwareContainer, "螢幕", "未提供");
        }
    }

    private String hdrTypeText(int type) {
        switch (type) {
            case Display.HdrCapabilities.HDR_TYPE_DOLBY_VISION:
                return "Dolby Vision";
            case Display.HdrCapabilities.HDR_TYPE_HDR10:
                return "HDR10";
            case Display.HdrCapabilities.HDR_TYPE_HLG:
                return "HLG";
            case Display.HdrCapabilities.HDR_TYPE_HDR10_PLUS:
                return "HDR10+";
            default:
                return "類型 " + type;
        }
    }

    private void renderCameraRows() {
        CameraManager manager = getSystemService(CameraManager.class);
        if (manager == null) {
            uiRow(hardwareContainer, "相機", "未提供");
            return;
        }
        try {
            String[] ids = manager.getCameraIdList();
            if (ids == null || ids.length == 0) {
                uiRow(hardwareContainer, "相機", "未提供");
                return;
            }
            for (String id : ids) {
                CameraCharacteristics chars =
                        manager.getCameraCharacteristics(id);
                Integer facing = chars.get(
                        CameraCharacteristics.LENS_FACING);
                String facingText = facing == null ? "未提供"
                        : facing == CameraCharacteristics
                                        .LENS_FACING_FRONT ? "前置"
                        : facing == CameraCharacteristics
                                        .LENS_FACING_BACK ? "後置"
                        : facing == CameraCharacteristics
                                        .LENS_FACING_EXTERNAL ? "外接"
                        : "未提供";
                Size pixelArray = chars.get(CameraCharacteristics
                        .SENSOR_INFO_PIXEL_ARRAY_SIZE);
                String megapixels = pixelArray == null ? "未提供"
                        : String.format(Locale.US, "%.1f MP（%d × %d）",
                                pixelArray.getWidth()
                                        * (double) pixelArray.getHeight()
                                        / 1000000.0,
                                pixelArray.getWidth(),
                                pixelArray.getHeight());
                float[] focals = chars.get(CameraCharacteristics
                        .LENS_INFO_AVAILABLE_FOCAL_LENGTHS);
                String focalText = "未提供";
                if (focals != null && focals.length > 0) {
                    StringBuilder sb = new StringBuilder();
                    for (float focal : focals) {
                        if (sb.length() > 0) {
                            sb.append("、");
                        }
                        sb.append(String.format(Locale.US,
                                "%.2f mm", focal));
                    }
                    focalText = sb.toString();
                }
                Boolean flash = chars.get(
                        CameraCharacteristics.FLASH_INFO_AVAILABLE);
                int[] ois = chars.get(CameraCharacteristics
                        .LENS_INFO_AVAILABLE_OPTICAL_STABILIZATION);
                boolean hasOis = false;
                if (ois != null) {
                    for (int mode : ois) {
                        if (mode == CameraCharacteristics
                                .LENS_OPTICAL_STABILIZATION_MODE_ON) {
                            hasOis = true;
                        }
                    }
                }
                String physical = "";
                if (Build.VERSION.SDK_INT >= 28) {
                    try {
                        int count = chars.getPhysicalCameraIds().size();
                        if (count > 0) {
                            physical = "\n實體鏡頭：" + count + " 個"
                                    + "（邏輯相機合併）";
                        }
                    } catch (Exception ignored) {
                    }
                }
                uiRow(hardwareContainer,
                        "相機 " + id + "（" + facingText + "）",
                        megapixels
                                + "\n焦距：" + focalText
                                + "\n閃光燈："
                                + (flash != null && flash
                                        ? "有" : "冇／未提供")
                                + "　光學防震 OIS："
                                + (hasOis ? "有" : "冇／未提供")
                                + physical);
            }
        } catch (Exception e) {
            uiRow(hardwareContainer, "相機", "未提供");
        }
    }

    private void renderTelephonyRows() {
        TelephonyManager tm = getSystemService(TelephonyManager.class);
        if (tm == null) {
            uiRow(hardwareContainer, "流動網絡", "未提供");
            return;
        }
        try {
            uiRow(hardwareContainer, "網絡營運商",
                    orUnavailable(tm.getNetworkOperatorName()));
        } catch (Exception e) {
            uiRow(hardwareContainer, "網絡營運商", "未提供");
        }
        try {
            uiRow(hardwareContainer, "SIM 營運商",
                    orUnavailable(tm.getSimOperatorName()));
        } catch (Exception e) {
            uiRow(hardwareContainer, "SIM 營運商", "未提供");
        }
        try {
            uiRow(hardwareContainer, "SIM 狀態",
                    simStateText(tm.getSimState()));
        } catch (Exception e) {
            uiRow(hardwareContainer, "SIM 狀態", "未提供");
        }
        try {
            String networkType = networkTypeText(
                    tm.getDataNetworkType());
            uiRow(hardwareContainer, "網絡制式", networkType);
        } catch (SecurityException e) {
            uiRow(hardwareContainer, "網絡制式",
                    "未提供（系統要電話權限，呢個 App 冇攞）");
        } catch (Exception e) {
            uiRow(hardwareContainer, "網絡制式", "未提供");
        }
        try {
            uiRow(hardwareContainer, "漫遊",
                    tm.isNetworkRoaming() ? "漫遊中" : "否／未提供");
        } catch (Exception e) {
            uiRow(hardwareContainer, "漫遊", "未提供");
        }
        if (Build.VERSION.SDK_INT >= 28) {
            try {
                SignalStrength signal = tm.getSignalStrength();
                uiRow(hardwareContainer, "訊號強度",
                        signal == null ? "未提供"
                                : cellSignalLevelText(signal.getLevel())
                                        + "（" + signal.getLevel()
                                        + " / 4）");
            } catch (SecurityException e) {
                uiRow(hardwareContainer, "訊號強度",
                        "未提供（系統要電話權限，呢個 App 冇攞）");
            } catch (Exception e) {
                uiRow(hardwareContainer, "訊號強度", "未提供");
            }
        } else {
            uiRow(hardwareContainer, "訊號強度",
                    "未提供（Android 9 以下唔公開）");
        }
    }

    private String simStateText(int state) {
        switch (state) {
            case TelephonyManager.SIM_STATE_READY:
                return "就緒";
            case TelephonyManager.SIM_STATE_ABSENT:
                return "冇 SIM 卡";
            case TelephonyManager.SIM_STATE_PIN_REQUIRED:
                return "要輸入 PIN";
            case TelephonyManager.SIM_STATE_PUK_REQUIRED:
                return "要輸入 PUK";
            case TelephonyManager.SIM_STATE_NETWORK_LOCKED:
                return "網絡鎖定";
            case TelephonyManager.SIM_STATE_NOT_READY:
                return "未就緒";
            case TelephonyManager.SIM_STATE_PERM_DISABLED:
                return "已永久停用";
            case TelephonyManager.SIM_STATE_CARD_IO_ERROR:
                return "SIM 卡讀取錯誤";
            case TelephonyManager.SIM_STATE_CARD_RESTRICTED:
                return "SIM 卡受限制";
            default:
                return "未提供";
        }
    }

    private String networkTypeText(int type) {
        switch (type) {
            case TelephonyManager.NETWORK_TYPE_LTE:
                return "4G LTE";
            case TelephonyManager.NETWORK_TYPE_NR:
                return "5G NR";
            case TelephonyManager.NETWORK_TYPE_UMTS:
            case TelephonyManager.NETWORK_TYPE_HSDPA:
            case TelephonyManager.NETWORK_TYPE_HSUPA:
            case TelephonyManager.NETWORK_TYPE_HSPA:
            case TelephonyManager.NETWORK_TYPE_HSPAP:
                return "3G";
            case TelephonyManager.NETWORK_TYPE_GPRS:
            case TelephonyManager.NETWORK_TYPE_EDGE:
            case TelephonyManager.NETWORK_TYPE_CDMA:
                return "2G";
            case TelephonyManager.NETWORK_TYPE_UNKNOWN:
                return "未提供";
            default:
                return "類型 " + type;
        }
    }

    private String cellSignalLevelText(int level) {
        switch (level) {
            case 0: // CellSignalStrength level
                return "冇訊號／未知";
            case 1: // CellSignalStrength level
                return "弱";
            case 2: // CellSignalStrength level
                return "中";
            case 3: // CellSignalStrength level
                return "強";
            case 4: // CellSignalStrength level
                return "極強";
            default:
                return "未提供";
        }
    }


    private int dp(int value) {
        return (int) TypedValue.applyDimension(
                TypedValue.COMPLEX_UNIT_DIP, value, getResources().getDisplayMetrics());
    }
}
