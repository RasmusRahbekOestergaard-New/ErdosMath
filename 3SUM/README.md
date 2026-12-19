# Integer 3SUM on the word RAM

[Submission.lean](Submission.lean) proves the deterministic time bound **O(n^1.81898961234)**. [CheckMission.lean](CheckMission.lean) derives the exact campaign target of 1.818989613926173611 and checks the ribbon rank statement.

See [3SUM.md](3SUM.md) for the argument, attribution and full build instructions. After building `Submission`, run the campaign checks from this directory.

```sh
lake env lean CheckMission.lean
```

[Big O Speedrun verification request #408](https://github.com/bigospeedrun/verifier/issues/408) uses the [original submission commit](https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/c345a5166cf39ccabab6dec28f836e85bc44b93d), where the verifier can find the proof at the repository root.

The 3SUM sources are covered by [LICENSE-3SUM](LICENSE-3SUM) and [NOTICE](NOTICE).
