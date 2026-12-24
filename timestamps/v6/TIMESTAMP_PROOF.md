# Cryptographic Timestamp Proof — paper_qubit-qudit-eof-additivity (v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_qubit-qudit-eof-additivity (v6)`
- **Proof Package Generated:** `2026-12-24 19:20:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8e83c707eb791d5562769ca6af40e433e0a58f88fa2a0a034f6de1f99dc3dc83`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 19:20:24 UTC** (signed by DigiCert, serial `0x4CA0764551E3307EE26310594FC2F3E1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 19:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_qubit_additivity_v6.pdf` | 788,912 | `90056990075f264b928dbc3f56c63c2b0b70139ab5bbcd03c90f2237de5488ce` |
| `goel_qubit_additivity_v6.tex` | 150,224 | `6a53fc8034584f861269f894aaf1c13a2b856f816d1df2f77d550d84a28810d5` |
| `goel_qubit_additivity_v6_source.zip` | 141,602 | `2428d1f2452d9ce3898cab7ff4c53c9d2dcd944da741f3049858e9ea12251a2e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8e83c707eb791d5562769ca6af40e433e0a58f88fa2a0a034f6de1f99dc3dc83`) at **`2026-12-24 19:20:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_qubit_additivity_v6.pdf.tsr` certifies `goel_qubit_additivity_v6.pdf` (SHA-256 `90056990075f264b928dbc3f56c63c2b0b70139ab5bbcd03c90f2237de5488ce`) at **`2026-12-24 19:20:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8e83c707eb791d5562769ca6af40e433e0a58f88fa2a0a034f6de1f99dc3dc83`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_qubit_additivity_v6.pdf.ots` certifies `goel_qubit_additivity_v6.pdf` (SHA-256 `90056990075f264b928dbc3f56c63c2b0b70139ab5bbcd03c90f2237de5488ce`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25610827
- **GitHub:** https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25610827`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/v6`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_qubit-qudit-eof-additivity`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_qubit_additivity_v6.pdf` and `goel_qubit_additivity_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
