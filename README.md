# kk tools

一個原生 Android 工具箱 app，藍牙電量係其中一個工具，用 Java 寫，冇用任何第三方 library，畫面用 Material Design 3 設計（配色、卡片、圓角掣、ripple）。

首頁工具按最近使用排序（上次用過嘅放最上），上面有搜尋框打字即時過濾。
最低支援 Android 8.0（API 26）。

## 功能

- 列出所有連接住嘅藍牙設備同其電量（要俾藍牙權限；電量靠設備回報，唔回報嘅會顯示「電量未知」）
- 手機電量詳情：電量 %、充電狀態、溫度、電壓、健康狀態、電池健康度 %（估算滿電容量 ÷ 設計容量，85% 以上估算較準並會記住），即時更新
- Wi-Fi 資訊：連接狀態、訊號強度、速度、IP 地址（讀 SSID 要定位權限）
- 儲存空間＋RAM：內置儲存用量同記憶體狀態
- 水平儀＋指南針：傾斜角度同方位
- 手電筒：開關閃光燈，連 SOS 模式；支援嘅機（Android 13+ 多級亮度硬件）可拉 slider 調亮度
- 裝置＋感應器大全：型號、Android 版本、CPU ABI、螢幕資料、開機時長，同全部感應器即時讀數
- 螢幕測試：全屏純色（紅/綠/藍/白/黑）查壞點，連多點觸控測試
- 音頻訊號產生器：20Hz–20kHz 正弦波（預設低音量，離開畫面自動停止）
- 磁力計：即時磁場強度 µT 同三軸值
- GPS 定位：當前緯度經度、高度（橢球高，支援嘅機加海拔）、衛星數、精度、大字時速（連最高時速）同方向；可複製座標同喺地圖開啟；離開頁面即停定位
- 運動記錄：開始/暫停/完成，即時顯示總里程、時間、配速（即時/平均）、時速、海拔、坡度（最近約 50 米）、累計爬升/下降；完成嘅記錄會自動保存（已保存記錄），之後可以逐段或者一次過導出全部 GPX / CSV 去下載/kk-tools，導出唔會自動刪除，要自己人手刪除；撳一段已保存記錄會用內置 OpenStreetMap 地圖顯示條路線（要上網載入 OSM 圖磚，app 因此有 INTERNET 權限；除圖磚外唔會連其他網絡）；記錄期間可以鎖屏（前景服務＋通知欄顯示里程，可直接暫停/繼續/完成）；記錄會寫檔保存，退出 app 或系統殺 process 後重新開會還原；暫停期間移動唔計里程
- Material Design 3 畫面

## 直接安裝（最快）

去 GitHub repo 嘅 Releases 頁面下載 `kk-tools.apk`，用 Android 手機撳嚟安裝。
第一次裝 APK 嗰陣，系統可能會問係咪容許呢個來源安裝，揀容許就得。
呢個係試玩版，唔係 Play Store 正式版。v1.8 起所有版本都用同一把簽名 key 簽名，可以直接裝新版覆蓋舊版；v1.7 或之前係每版唔同 key，由嗰啲版本升上嚟要先卸載舊版一次。

## 自己改／自己 build

1. Windows 裝 Android Studio（免費）
2. Open 呢個 folder（`android-trial-app`）
3. 等 Gradle sync 完，撳綠色 ▶ 就會 build 同裝落手機／模擬器

主要程式碼喺：
`app/src/main/java/com/kwok/trialapp/MainActivity.java`

畫面 layout 喺：
`app/src/main/res/layout/activity_main.xml`

## 下載／雲端 build

GitHub Actions 會自動 build APK：

- 普通 push：喺 Actions 頁面下載 artifact 入面嘅 `kk-tools.apk`
- 打版本 tag（例如 `v1.7`）：自動出 Release，APK 喺 Releases 頁面直接下載

## 權限同私隱

- 藍牙電量工具要 `BLUETOOTH_CONNECT` 權限（Android 12+），只用嚟列出連接住嘅設備
- 手機電量詳情、裝置＋感應器、螢幕測試、音頻訊號產生器、磁力計唔使權限（心率感應器要身體感應器權限，呢個 app 唔會讀取）
- 個 app 冇網絡權限，唔會收集或者傳送任何資料
