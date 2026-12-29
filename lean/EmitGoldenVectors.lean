import FirecrackerCodeCert.Spec.VectorSchema

/-!
# Deterministic Golden-Vector Emitter (`EmitGoldenVectors.lean`)

Writes `128` deterministic accept + reject vectors (`64` accept, `64` reject;
`32` per pillar: `112` Rust + `16` WSL2 C11 seccomp-BPF) terminated by a single
LF via `IO.print`. Supports `--stdout` for CI `diff -u ../artifacts/golden_vectors.json -`.
-/

open FirecrackerCodeCert.Spec

def main (args : List String) : IO Unit := do
  let out := renderGoldenFileJson allGoldenVectors
  match args with
  | ["--stdout"] =>
    IO.print out
  | ["--write", path] =>
    IO.FS.writeFile path out
  | _ =>
    IO.FS.writeFile "../artifacts/golden_vectors.json" out
    IO.print out
