import Mathlib

def wishpool_target_prop : Prop :=
  let Tree (n : ℕ) : Type :=
    {data : (Fin n → Fin n) × Fin n //
      data.1 data.2 = data.2 ∧ ∀ v : Fin n, ∃ k : ℕ, (data.1^[k]) v = data.2}
  let height (n : ℕ) (T : Tree n) : ℕ := by
    classical
    exact Finset.univ.sup (fun v => Nat.find (T.property.2 v)) + 1
  let internalCount (n : ℕ) (T : Tree n) : ℕ :=
    Nat.card {v : Fin n // ∃ w : Fin n, w ≠ T.val.2 ∧ T.val.1 w = v}
  let QualifyingTree (n : ℕ) : Type :=
    {T : Tree n // height n T = internalCount n T}
  let rootedIso (n : ℕ) (T S : QualifyingTree n) : Prop :=
    ∃ e : Fin n ≃ Fin n, e T.val.val.2 = S.val.val.2 ∧
      ∀ v : Fin n, e (T.val.val.1 v) = S.val.val.1 (e v)
  let a (n : ℕ) : ℕ := Nat.card (Quot (rootedIso n))
  let X : PowerSeries ℤ := PowerSeries.X
  a 0 = 0 ∧
    PowerSeries.mk (fun n => (a n : ℤ)) =
      X ^ 5 * (X ^ 2 - X + 1) *
        PowerSeries.invOfUnit ((X - 1) ^ 2 * (X + 1) * (2 * X - 1) ^ 2) 1 ∧
    (a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 1 ∧ a 6 = 4 ∧ a 7 = 14) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = 5 * a (n - 1) - 7 * a (n - 2) - a (n - 3) +
        8 * a (n - 4) - 4 * a (n - 5))
