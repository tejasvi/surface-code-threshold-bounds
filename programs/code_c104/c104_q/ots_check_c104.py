"""Offline OTS stamp check for the q = .104 certificate freeze (the Stage 2 s2_q/ots_check_s2.py with the certificate's
names; the freeze is stamped before any certificate record exists): OTSFILE must be an OpenTimestamps detached proof (magic header,
version 1, sha256 file-hash op) whose stamped digest equals sha256(FILE).  The Bitcoin attestation itself is checked on
main with `ots verify` once the calendars have committed; this gate checks that the stamp exists and belongs to exactly
this file.  A TEST registration (name TEST-NOT-A-REGISTRATION) accepts in place of a stamp the marker line
"TEST-NOT-STAMPED <sha256 of FILE>" (kit tests make no outward call).
usage: ots_check_c104.py pw_s3_c104_FINAL.json FILE OTSFILE"""
import sys, json, hashlib
MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
reg = json.load(open(sys.argv[1]))
h = hashlib.sha256(open(sys.argv[2], "rb").read())
b = open(sys.argv[3], "rb").read()
if reg["name"] == "TEST-NOT-A-REGISTRATION" and b == f"TEST-NOT-STAMPED {h.hexdigest()}\n".encode():
    print("OTS TEST marker ok", sys.argv[2]); sys.exit(0)
ok = b[:31] == MAGIC and b[31:33] == b"\x01\x08" and b[33:65] == h.digest()
print("OTS stamp", "ok" if ok else "MISMATCH", sys.argv[2])
sys.exit(0 if ok else 3)
