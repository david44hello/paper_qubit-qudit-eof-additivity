# Cryptographic Timestamp Proof — paper_qubit-qudit-eof-additivity (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_qubit-qudit-eof-additivity (v5)`
- **Proof Package Generated:** `2026-12-24 03:12:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f94ebf6f6ede73ccb79021ff4fbde36f877d7a7eaef4579f5924623b64e1c98d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:12:27 UTC** (signed by DigiCert, serial `0x2A2F1C005F80CDD35CD1AA90D3CD99C2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_qubit_additivity_v5.pdf` | 787,291 | `794799c771d70d9069b98e81b92c86529a0484dbf2256170376af088eea0cf4f` |
| `goel_qubit_additivity_v5.tex` | 148,864 | `e7948494d22cbeac2e0470ff0bd71a29a1e19d4d9948b5727b9d8b604412c429` |
| `goel_qubit_additivity_v5_source.zip` | 141,224 | `c6a47b2725a04bcc06be437ba5eeba7d8670e576c22ef4488c1cd0bce397cf73` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f94ebf6f6ede73ccb79021ff4fbde36f877d7a7eaef4579f5924623b64e1c98d`) at **`2026-12-24 03:12:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_qubit_additivity_v5.pdf.tsr` certifies `goel_qubit_additivity_v5.pdf` (SHA-256 `794799c771d70d9069b98e81b92c86529a0484dbf2256170376af088eea0cf4f`) at **`2026-12-24 03:12:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f94ebf6f6ede73ccb79021ff4fbde36f877d7a7eaef4579f5924623b64e1c98d`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_qubit_additivity_v5.pdf.ots` certifies `goel_qubit_additivity_v5.pdf` (SHA-256 `794799c771d70d9069b98e81b92c86529a0484dbf2256170376af088eea0cf4f`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567388
- **GitHub:** https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567388`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_qubit-qudit-eof-additivity`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_qubit-qudit-eof-additivity (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_qubit_additivity_v5.pdf` and `goel_qubit_additivity_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
