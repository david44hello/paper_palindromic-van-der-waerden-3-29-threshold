# Cryptographic Timestamp Proof — paper_palindromic-van-der-waerden-3-29-threshold (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_palindromic-van-der-waerden-3-29-threshold (v3)`
- **Proof Package Generated:** `2026-12-27 07:30:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0ed90d3b77d3ec639777313b534fb7e879b4452cc7216afeaeaac90d971d8859`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 07:30:21 UTC** (signed by DigiCert, serial `0x2AC8B9DE8131845C7B5A271D2B33DB5D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 07:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `palindromic_vdw_3_29_threshold_v3.pdf` | 380,518 | `a5dcce4103dd06df5a67462b06564db68cfcddee0e9c9124a126277c4a9e707d` |
| `palindromic_vdw_3_29_threshold_v3.tex` | 21,030 | `11f057e880a80551a1b0f4e428d53a52bcbad6e6dd4a446dd00f8314a399cedf` |
| `palindromic_vdw_3_29_threshold_v3_source.zip` | 8,463 | `b4a07a824951b3ebb0d1cea5d18b479116573e37d0a1bae0c92e7c38bace0662` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0ed90d3b77d3ec639777313b534fb7e879b4452cc7216afeaeaac90d971d8859`) at **`2026-12-27 07:30:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `palindromic_vdw_3_29_threshold_v3.pdf.tsr` certifies `palindromic_vdw_3_29_threshold_v3.pdf` (SHA-256 `a5dcce4103dd06df5a67462b06564db68cfcddee0e9c9124a126277c4a9e707d`) at **`2026-12-27 07:30:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0ed90d3b77d3ec639777313b534fb7e879b4452cc7216afeaeaac90d971d8859`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `palindromic_vdw_3_29_threshold_v3.pdf.ots` certifies `palindromic_vdw_3_29_threshold_v3.pdf` (SHA-256 `a5dcce4103dd06df5a67462b06564db68cfcddee0e9c9124a126277c4a9e707d`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25678734
- **GitHub:** https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25678734`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_palindromic-van-der-waerden-3-29-threshold (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `palindromic_vdw_3_29_threshold_v3.pdf` and `palindromic_vdw_3_29_threshold_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
