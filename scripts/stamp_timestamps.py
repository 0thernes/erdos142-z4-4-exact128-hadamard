"""Mint or verify an RFC 3161 timestamp over the current file inventory."""
import argparse
import hashlib
import os
from pathlib import Path
import ssl
import subprocess
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "MANIFEST.sha256"
STAMP = ROOT / "MANIFEST.sha256.tsr"


def roots():
    # OpenSSL on Windows may be independent of Python's certificate store.
    certs = ssl.create_default_context().get_ca_certs(binary_form=True)
    if not certs:
        raise RuntimeError("No trusted certificate authorities found")
    return "".join(ssl.DER_cert_to_PEM_cert(c) for c in certs)


def verify(stamp, query=None):
    with tempfile.TemporaryDirectory() as work:
        trust = Path(work) / "roots.pem"
        trust.write_text(roots(), encoding="ascii")
        if query is not None:
            original = Path(work) / "request.tsq"
            original.write_bytes(query)
            subprocess.run(["openssl", "ts", "-verify", "-in", str(stamp),
                            "-queryfile", str(original), "-CAfile", str(trust)], check=True)
        subprocess.run(["openssl", "ts", "-verify", "-in", str(stamp),
                        "-data", str(MANIFEST), "-CAfile", str(trust)], check=True)


def mint():
    # Only the message imprint and protocol fields leave the machine.
    query = subprocess.run(["openssl", "ts", "-query", "-data", str(MANIFEST),
                            "-sha256", "-cert"], stdout=subprocess.PIPE, check=True).stdout
    request = urllib.request.Request("http://timestamp.digicert.com", data=query,
                                     headers={"Content-Type": "application/timestamp-query"})
    with urllib.request.urlopen(request, timeout=40) as response:
        reply = response.read(65537)
    if not 0 < len(reply) <= 65536:
        raise ValueError("Unexpected timestamp response size")
    with tempfile.TemporaryDirectory(dir=ROOT) as work:
        candidate = Path(work) / "response.tsr"
        candidate.write_bytes(reply)
        verify(candidate, query)
        os.replace(candidate, STAMP)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true", help="Local signature and message imprint check")
    mode.add_argument("--mint", action="store_true", help="Request and verify a new timestamp")
    args = parser.parse_args()
    if args.mint:
        mint()
    else:
        verify(STAMP)
    print("Verified RFC 3161 token for SHA-256", hashlib.sha256(MANIFEST.read_bytes()).hexdigest())
