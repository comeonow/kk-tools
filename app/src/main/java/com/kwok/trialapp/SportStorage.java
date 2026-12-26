package com.kwok.trialapp;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.io.OutputStream;

/**
 * Moves sport record files between the two possible storage roots:
 * the regular files dir (included in Android Auto Backup and
 * device-to-device transfer) and the no-backup files dir (never
 * backed up or transferred). Which root is in use is the user's
 * cloud-backup toggle; this class only makes the files follow it.
 *
 * Pure Java (no Android APIs) so the move/merge logic can be unit
 * tested on a desktop JVM.
 */
final class SportStorage {

    private SportStorage() {
    }

    /**
     * Merge every sport file found in {@code otherDir} into
     * {@code selectedDir}: the live session files plus everything in
     * sport_history/. When both sides have the same file the newer
     * copy wins (ties go to the longer file), so a half-finished
     * earlier move or an upgrade from a version that stored records
     * in the other root self-heals instead of losing data.
     *
     * @return true when otherDir holds no sport files afterwards;
     *         false if anything could not be moved (the source copy
     *         is left in place in that case, never deleted).
     */
    static boolean reconcile(File selectedDir, File otherDir) {
        if (selectedDir == null || otherDir == null) {
            return false;
        }
        if (sameDir(selectedDir, otherDir)) {
            return true;
        }
        boolean ok = true;
        ok &= moveFile(new File(otherDir, "sport_session.meta"),
                new File(selectedDir, "sport_session.meta"));
        ok &= moveFile(new File(otherDir, "sport_points.csv"),
                new File(selectedDir, "sport_points.csv"));
        File otherHistory = new File(otherDir, "sport_history");
        File[] files = otherHistory.listFiles();
        if (files != null) {
            File selectedHistory = new File(selectedDir, "sport_history");
            for (File f : files) {
                if (f.isFile() && !f.getName().endsWith(".tmp")) {
                    ok &= moveFile(f, new File(selectedHistory,
                            f.getName()));
                }
            }
        }
        return ok;
    }

    private static boolean sameDir(File a, File b) {
        try {
            return a.getCanonicalPath().equals(b.getCanonicalPath());
        } catch (Exception e) {
            return a.getAbsolutePath().equals(b.getAbsolutePath());
        }
    }

    /**
     * Move src onto dst, merging when dst already exists. The source
     * is deleted only after the destination is known to hold the
     * winning copy.
     */
    static boolean moveFile(File src, File dst) {
        if (!src.isFile()) {
            return true; // nothing to move
        }
        if (dst.isFile()) {
            long srcTime = src.lastModified();
            long dstTime = dst.lastModified();
            boolean srcWins = srcTime > dstTime
                    || (srcTime == dstTime
                            && src.length() > dst.length());
            if (!srcWins) {
                // Destination already holds the newer (or equal)
                // copy; the source is a stale duplicate.
                return src.delete() || !src.exists();
            }
        }
        File parent = dst.getParentFile();
        if (parent != null && !parent.exists() && !parent.mkdirs()
                && !parent.exists()) {
            return false;
        }
        File tmp = new File(parent, dst.getName() + ".move-tmp");
        if (!copyFile(src, tmp)) {
            tmp.delete();
            return false;
        }
        tmp.setLastModified(src.lastModified());
        if (tmp.length() != src.length()) {
            tmp.delete();
            return false;
        }
        if (!tmp.renameTo(dst)) {
            // rename can refuse to replace an existing file on some
            // filesystems; fall back to copying over dst directly.
            if (!copyFile(tmp, dst)) {
                tmp.delete();
                return false;
            }
            dst.setLastModified(src.lastModified());
            tmp.delete();
            if (dst.length() != src.length()) {
                return false;
            }
        }
        return src.delete() || !src.exists();
    }

    private static boolean copyFile(File src, File dst) {
        try (InputStream in = new FileInputStream(src);
                OutputStream out = new FileOutputStream(dst)) {
            byte[] buf = new byte[8192];
            int n;
            while ((n = in.read(buf)) > 0) {
                out.write(buf, 0, n);
            }
            out.flush();
            return true;
        } catch (Exception e) {
            return false;
        }
    }
}
