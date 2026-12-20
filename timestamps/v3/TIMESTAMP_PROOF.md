# Cryptographic Timestamp Proof — Paper 150-A/A v3

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `Paper 150-A/A v3`
- **Proof Package Generated:** `2026-12-20 23:01:55 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2600392cc83022a069e8213503faa4221bcb99d5a3b2a71d0fa11e1f4e9c93ec`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 23:01:53 UTC** (signed by DigiCert, serial `0x125561BD79650C003AA46713B53E3DE5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 23:01 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_qubit_additivity_v3_a88a4da8.pdf` | 815,945 | `9df9d01078e8c809f208582e23e1fd2c484ee022f41d0c5ccce15ae901121cd6` |
| `150_v3_source.zip` | 142,153 | `71b78f6da76bf4398b91e0164d23a0568b2bb63e0017607b672ed5af2b286426` |
| `150_v3_arxiv_quant-ph.tar.gz` | 354,818 | `6b606fb6090800b3f8a16fa1209047bde30417ecf1393de6a8bb599489066e7c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2600392cc83022a069e8213503faa4221bcb99d5a3b2a71d0fa11e1f4e9c93ec`) at **`2026-12-20 23:01:53 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_qubit_additivity_v3_a88a4da8.pdf.tsr` certifies `goel_qubit_additivity_v3_a88a4da8.pdf` (SHA-256 `9df9d01078e8c809f208582e23e1fd2c484ee022f41d0c5ccce15ae901121cd6`) at **`2026-12-20 23:01:53 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2600392cc83022a069e8213503faa4221bcb99d5a3b2a71d0fa11e1f4e9c93ec`) — **Pending Bitcoin confirmation — submitted 2026-12-20 23:01 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_qubit_additivity_v3_a88a4da8.pdf.ots` certifies `goel_qubit_additivity_v3_a88a4da8.pdf` (SHA-256 `9df9d01078e8c809f208582e23e1fd2c484ee022f41d0c5ccce15ae901121cd6`) — **Pending Bitcoin confirmation — submitted 2026-12-20 23:01 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_qubit_additivity_v3_a88a4da8.pdf` and `goel_qubit_additivity_v3_a88a4da8.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
