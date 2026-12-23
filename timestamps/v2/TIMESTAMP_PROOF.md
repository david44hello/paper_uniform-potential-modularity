# Cryptographic Timestamp Proof — paper_uniform-potential-modularity (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_uniform-potential-modularity (v2)`
- **Proof Package Generated:** `2026-12-23 13:21:14 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a2a174167309df134efdb43e0eb9cba9445e0b489a1607ef1db4626f619eb23d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:21:13 UTC** (signed by DigiCert, serial `0x97F55ECDE078CDF1191345CB0AA8E9F5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 13:21 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `uniform_potential_modularity_v2.pdf` | 1,218,571 | `4897935e37d3f64f865c6b12af9a2fca43dca9fc9aa27a41107da428a8dc4161` |
| `uniform_potential_modularity_v2_source.zip` | 195,841 | `84c061fc8b60bba550a6bd4aa212fc50b2ebda8995dde620176735d50c6ec74f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a2a174167309df134efdb43e0eb9cba9445e0b489a1607ef1db4626f619eb23d`) at **`2026-12-23 13:21:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `uniform_potential_modularity_v2.pdf.tsr` certifies `uniform_potential_modularity_v2.pdf` (SHA-256 `4897935e37d3f64f865c6b12af9a2fca43dca9fc9aa27a41107da428a8dc4161`) at **`2026-12-23 13:21:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a2a174167309df134efdb43e0eb9cba9445e0b489a1607ef1db4626f619eb23d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `uniform_potential_modularity_v2.pdf.ots` certifies `uniform_potential_modularity_v2.pdf` (SHA-256 `4897935e37d3f64f865c6b12af9a2fca43dca9fc9aa27a41107da428a8dc4161`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25566999
- **GitHub:** https://github.com/david44hello/paper_uniform-potential-modularity/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25566999`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_uniform-potential-modularity/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_uniform-potential-modularity`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_uniform-potential-modularity (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `uniform_potential_modularity_v2.pdf` and `uniform_potential_modularity_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
