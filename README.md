# Euclid's lemma

If a prime divides a product ab, it divides a or b.

**Source:** Wikipedia, "Euclid's lemma".
**Status:** verified, Tier 0. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

## What is checked

`Theorems/EuclidLemma/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Bezout route: p not dividing a gives IsCoprime p a (prime is irreducible in Z), then IsCoprime.dvd_of_dvd_mul_left. Did not cite Nat.Prime.dvd_mul / Int.Prime.dvd_mul / Prime.dvd_or_dvd.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
