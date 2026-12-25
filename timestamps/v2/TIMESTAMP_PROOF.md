# Cryptographic Timestamp Proof — paper_palindromic-van-der-waerden-3-29-threshold (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_palindromic-van-der-waerden-3-29-threshold (v2)`
- **Proof Package Generated:** `2026-12-25 19:30:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `76cc3447911da5a1a4977e9d9c3521f7548b41fe3fd21565a3c873c515df250d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 19:30:20 UTC** (signed by DigiCert, serial `0x4810C9FD44AA48E9831EEFE67652FE39`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 19:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `palindromic_vdw_3_29_threshold_v2.pdf` | 454,738 | `4bdfe909aa87c7f90cfa126a6890d93378208b48d020566dd18d9d26489219bc` |
| `palindromic_vdw_3_29_threshold_v2.tex` | 33,342 | `4c75a955fee4c1eee4cbfa1502283a7c52200fcb2a97fe0737abf00b847710be` |
| `palindromic_vdw_3_29_threshold_v2_source.zip` | 11,416 | `41a927c1bd0494cb3b91cddb99e387f271928dd27dc1c489bfd7406a75df3172` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `76cc3447911da5a1a4977e9d9c3521f7548b41fe3fd21565a3c873c515df250d`) at **`2026-12-25 19:30:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `palindromic_vdw_3_29_threshold_v2.pdf.tsr` certifies `palindromic_vdw_3_29_threshold_v2.pdf` (SHA-256 `4bdfe909aa87c7f90cfa126a6890d93378208b48d020566dd18d9d26489219bc`) at **`2026-12-25 19:30:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `76cc3447911da5a1a4977e9d9c3521f7548b41fe3fd21565a3c873c515df250d`) — **Pending Bitcoin confirmation — submitted 2026-12-25 19:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `palindromic_vdw_3_29_threshold_v2.pdf.ots` certifies `palindromic_vdw_3_29_threshold_v2.pdf` (SHA-256 `4bdfe909aa87c7f90cfa126a6890d93378208b48d020566dd18d9d26489219bc`) — **Pending Bitcoin confirmation — submitted 2026-12-25 19:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25638819
- **GitHub:** https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25638819`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_palindromic-van-der-waerden-3-29-threshold (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `palindromic_vdw_3_29_threshold_v2.pdf` and `palindromic_vdw_3_29_threshold_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
