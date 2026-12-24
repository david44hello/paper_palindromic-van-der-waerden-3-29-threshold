# Cryptographic Timestamp Proof — paper_palindromic-van-der-waerden-3-29-threshold (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_palindromic-van-der-waerden-3-29-threshold (v1)`
- **Proof Package Generated:** `2026-12-24 15:40:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3101db6d70d19cde4c0fcdbb8dbd3224cdfbb7fb5853b96742c28aa26ef7d5d7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 15:40:12 UTC** (signed by DigiCert, serial `0x973C3AC75F7E31BFACED1EDA3C10500F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 15:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `palindromic_vdw_3_29_threshold_v1.pdf` | 450,712 | `0962a667f45b7e6a3212ef55f0a37c00092abd736ad34c78ebf60b6a742faede` |
| `palindromic_vdw_3_29_threshold_v1.tex` | 32,865 | `44db60bcbc5a7221b0518ea05a268b279c98f35dc9f012859233ded45e798d8e` |
| `palindromic_vdw_3_29_threshold_v1_source.zip` | 11,333 | `84ad02794cd00f032d2ce2c3b55ffd1af569e1defe2ab5d6d4523c342a6f2c07` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3101db6d70d19cde4c0fcdbb8dbd3224cdfbb7fb5853b96742c28aa26ef7d5d7`) at **`2026-12-24 15:40:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `palindromic_vdw_3_29_threshold_v1.pdf.tsr` certifies `palindromic_vdw_3_29_threshold_v1.pdf` (SHA-256 `0962a667f45b7e6a3212ef55f0a37c00092abd736ad34c78ebf60b6a742faede`) at **`2026-12-24 15:40:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3101db6d70d19cde4c0fcdbb8dbd3224cdfbb7fb5853b96742c28aa26ef7d5d7`) — **Pending Bitcoin confirmation — submitted 2026-12-24 15:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `palindromic_vdw_3_29_threshold_v1.pdf.ots` certifies `palindromic_vdw_3_29_threshold_v1.pdf` (SHA-256 `0962a667f45b7e6a3212ef55f0a37c00092abd736ad34c78ebf60b6a742faede`) — **Pending Bitcoin confirmation — submitted 2026-12-24 15:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25605648
- **GitHub:** https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/tree/v1
- **Wayback Machine** (`https://zenodo.org/records/25605648`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_palindromic-van-der-waerden-3-29-threshold (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `palindromic_vdw_3_29_threshold_v1.pdf` and `palindromic_vdw_3_29_threshold_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
