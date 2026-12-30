# Replaying a target

Use a clean checkout on Linux with Elan, Git, bubblewrap and user namespaces.
Enter the target directory. For targets importing Mathlib, fetch the pinned
dependency cache with `lake exe cache get`. Put the bundled external checker
on the search path with `export PATH="$(lean --print-prefix)/bin:$PATH"`.

```sh
lake build
lake comparator
```

The default build compiles the trusted statement and challenge. Only
`Challenge.lean` contains the unproved placeholder that specifies the task.
Lake builds `Solution.lean` separately in its sandbox, compares the target
and checks the proof with Lean and nanoda. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

Review the statement, challenge, pins and comparator configuration independently
of the solution. The [workflow](../.github/workflows/proofs.yml) also compares
Lean’s direct dependencies for the challenge and solution and checks the two
kernel reports. Acceptance concerns the stated theorem only. These are
replays of existing work, with no claim of novelty or human peer review.
