# Cryptographic Timestamp Proof — paper_unplaced-fossils-recover-speciation-extinction (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_unplaced-fossils-recover-speciation-extinction (v3)`
- **Proof Package Generated:** `2026-12-23 01:33:12 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fd0e23e9f42aa1b7b04656a1f0bf02837324d00d836d278bf33a85e04dffb21d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:33:06 UTC** (signed by DigiCert, serial `0x03AE0AAD0F653FB7C2F780E87E43F102`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:33 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `unplaced_fossils_recover_speciation_extinction_v3.pdf` | 809,976 | `8afec6f672827957a819a58a1c8f338a4502dae641730d484edb576651ffd5db` |
| `unplaced_fossils_recover_speciation_extinction_v3.tex` | 129,415 | `a1f717272703b85d0e7c07cfc975591b8c5529051e24d9b2e2f6b8c3e7b751ce` |
| `S027-A_A_v3_source.zip` | 141,673 | `ef58d30af80179e11874861cc24ac4ae576389128a2ffd103a9b60ff272c39aa` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fd0e23e9f42aa1b7b04656a1f0bf02837324d00d836d278bf33a85e04dffb21d`) at **`2026-12-23 01:33:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `unplaced_fossils_recover_speciation_extinction_v3.pdf.tsr` certifies `unplaced_fossils_recover_speciation_extinction_v3.pdf` (SHA-256 `8afec6f672827957a819a58a1c8f338a4502dae641730d484edb576651ffd5db`) at **`2026-12-23 01:33:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fd0e23e9f42aa1b7b04656a1f0bf02837324d00d836d278bf33a85e04dffb21d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `unplaced_fossils_recover_speciation_extinction_v3.pdf.ots` certifies `unplaced_fossils_recover_speciation_extinction_v3.pdf` (SHA-256 `8afec6f672827957a819a58a1c8f338a4502dae641730d484edb576651ffd5db`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548472
- **GitHub:** https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548472`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_unplaced-fossils-recover-speciation-extinction`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_unplaced-fossils-recover-speciation-extinction (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `unplaced_fossils_recover_speciation_extinction_v3.pdf` and `unplaced_fossils_recover_speciation_extinction_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
