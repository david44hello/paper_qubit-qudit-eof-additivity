# Cryptographic Timestamp Proof — paper_qubit-qudit-eof-additivity (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_qubit-qudit-eof-additivity (v4)`
- **Proof Package Generated:** `2026-12-23 05:15:38 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `791001afabaad44ed5ab0ead23fba261cae44b7762d7691e32b9403d5101a8ab`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:15:29 UTC** (signed by DigiCert, serial `0x1FE73B60C0390ABD602EC18333E45B1B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 05:15 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_qubit_additivity_v4.pdf` | 788,179 | `71991162c2d02c9bc6e40914fb3856e3c2e5ea23c5a604bbcecabba245bb3f63` |
| `goel_qubit_additivity_v4_source.zip` | 141,450 | `781fb4ea2a881caba7c54f45527b3682448f16f8b4c800c96d40c4d749027285` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `791001afabaad44ed5ab0ead23fba261cae44b7762d7691e32b9403d5101a8ab`) at **`2026-12-23 05:15:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_qubit_additivity_v4.pdf.tsr` certifies `goel_qubit_additivity_v4.pdf` (SHA-256 `71991162c2d02c9bc6e40914fb3856e3c2e5ea23c5a604bbcecabba245bb3f63`) at **`2026-12-23 05:15:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `791001afabaad44ed5ab0ead23fba261cae44b7762d7691e32b9403d5101a8ab`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_qubit_additivity_v4.pdf.ots` certifies `goel_qubit_additivity_v4.pdf` (SHA-256 `71991162c2d02c9bc6e40914fb3856e3c2e5ea23c5a604bbcecabba245bb3f63`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25552633
- **GitHub:** https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25552633`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_qubit-qudit-eof-additivity`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_qubit-qudit-eof-additivity (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_qubit_additivity_v4.pdf` and `goel_qubit_additivity_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
