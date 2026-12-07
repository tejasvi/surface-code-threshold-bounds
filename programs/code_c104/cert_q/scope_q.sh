# Sourced by the cert_q gate runners (bash).  run_scoped UNIT MEM_GB OUT cmd...: run cmd with stdout to OUT in its own
# transient systemd scope with MemoryMax = MEM_GB and no swap (box rule: one scope per process), as the calling user,
# with the certificate environment.  GATE_NOSCOPE=1 (local TEST runs only): no scope, same environment.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1
run_scoped() {
  local u=$1 m=$2 o=$3; shift 3
  if [ "${GATE_NOSCOPE:-0}" = 1 ]; then "$@" > "$o"; return; fi
  sudo -n systemd-run --scope --quiet --uid="$(id -u)" --gid="$(id -g)" --unit="$u" -p MemoryMax="${m}G" -p MemorySwapMax=0 -- \
    env HOME="$HOME" PATH="$PATH" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
    OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1 "$@" > "$o"
}
export -f run_scoped
