-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.UnorderedTrees.A358587

open D5.S3.Combinatorics.UnorderedTrees

private abbrev RawTree (n : ℕ) : Type :=
  {data : (Fin n → Fin n) × Fin n //
    data.1 data.2 = data.2 ∧ ∀ v : Fin n, ∃ k : ℕ, (data.1^[k]) v = data.2}

private noncomputable def rawHeight (n : ℕ) (T : RawTree n) : ℕ := by
  classical
  exact Finset.univ.sup (fun v => Nat.find (T.property.2 v)) + 1

private noncomputable def rawInternalCount (n : ℕ) (T : RawTree n) : ℕ :=
  Nat.card {v : Fin n // ∃ w : Fin n, w ≠ T.val.2 ∧ T.val.1 w = v}

private abbrev QualifyingTree (n : ℕ) : Type :=
  {T : RawTree n // rawHeight n T = rawInternalCount n T}

private def rootedIso (n : ℕ) (T S : QualifyingTree n) : Prop :=
  ∃ e : Fin n ≃ Fin n, e T.val.val.2 = S.val.val.2 ∧
    ∀ v : Fin n, e (T.val.val.1 v) = S.val.val.1 (e v)

private noncomputable def count (n : ℕ) : ℕ := Nat.card (Quot (rootedIso n))

private def toTree {n : ℕ} (T : RawTree n) : ParentTree.Tree (Fin n) :=
  ⟨T.val.1, T.val.2, T.property.1, T.property.2⟩

private theorem height_eq {n : ℕ} (T : RawTree n) :
    rawHeight n T = ParentTree.height (toTree T) := by
  classical
  unfold rawHeight ParentTree.height
  apply congrArg (fun d : Fin n → ℕ => (Finset.univ : Finset (Fin n)).sup d + 1)
  funext v
  apply Nat.le_antisymm
  · exact Nat.find_min' (T.property.2 v) (ParentTree.reaches_depth (toTree T) v)
  · exact ParentTree.depth_le (toTree T) (Nat.find_spec (T.property.2 v))

private theorem internalCount_eq {n : ℕ} (T : RawTree n) :
    rawInternalCount n T = ParentTree.internalCount (toTree T) := by
  classical
  unfold rawInternalCount ParentTree.internalCount
  rw [Nat.card_eq_fintype_card] <;> exact Fintype.card_congr (Equiv.refl _)

private noncomputable def toClass {n : ℕ} (T : QualifyingTree n) : ParentTree.TreeClass n :=
  Quotient.mk (ParentTree.treeSetoid n) (toTree T.val)

private theorem toClass_qualifies {n : ℕ} (T : QualifyingTree n) :
    ParentTree.classHeight (toClass T) = ParentTree.classInternalCount (toClass T) := by
  change ParentTree.height (toTree T.val) = ParentTree.internalCount (toTree T.val)
  rw [← height_eq, ← internalCount_eq]
  exact T.property

private noncomputable def toQualifying {n : ℕ} :
    Quot (rootedIso n) → ForkDecoration.Qualifying n :=
  Quot.lift (fun T => ⟨toClass T, toClass_qualifies T⟩) (by
    intro T S h
    obtain ⟨e, hr, hp⟩ := h
    apply Subtype.ext
    change toClass T = toClass S
    unfold toClass
    apply Quotient.sound
    exact (ParentTree.code_eq_iff_iso (toTree T.val) (toTree S.val)).mpr ⟨⟨e, hr, hp⟩⟩)

private theorem toQualifying_injective (n : ℕ) : Function.Injective (@toQualifying n) := by
  intro x y
  refine Quot.inductionOn x ?_
  intro T
  refine Quot.inductionOn y ?_
  intro S h
  have hClasses : toClass T = toClass S := congrArg Subtype.val h
  unfold toClass at hClasses
  have hCodes := Quotient.exact hClasses
  obtain ⟨e⟩ := (ParentTree.code_eq_iff_iso (toTree T.val) (toTree S.val)).mp hCodes
  exact Quot.sound ⟨e.equiv, e.root_eq, e.parent_eq⟩

private theorem toQualifying_surjective (n : ℕ) : Function.Surjective (@toQualifying n) := by
  rintro ⟨q, hq⟩
  revert hq
  refine Quotient.inductionOn q ?_
  intro T hT
  let raw : RawTree n := ⟨(T.parent, T.root), T.fixed_root, T.reaches⟩
  have hRaw : toTree raw = T := by cases T; rfl
  have hHeight : rawHeight n raw = rawInternalCount n raw := by
    rw [height_eq, internalCount_eq, hRaw]
    exact hT
  refine ⟨Quot.mk (rootedIso n) ⟨raw, hHeight⟩, ?_⟩
  apply Subtype.ext
  change Quotient.mk (ParentTree.treeSetoid n) (toTree raw) =
    Quotient.mk (ParentTree.treeSetoid n) T
  rw [hRaw]

private theorem count_eq (n : ℕ) : count n = ParentTree.a n := by
  classical
  have equiv := Equiv.ofBijective (@toQualifying n)
    ⟨toQualifying_injective n, toQualifying_surjective n⟩
  calc
    count n = Nat.card (ForkDecoration.Qualifying n) := Nat.card_congr equiv
    _ = ParentTree.a n := by
      unfold ParentTree.a
      rw [Nat.card_eq_fintype_card] <;> exact Fintype.card_congr (Equiv.refl _)

/-- Applies the fixed Trureturing enumeration to the isomorphism quotient in Target.lean. -/
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  let X : PowerSeries ℤ := PowerSeries.X
  change count 0 = 0 ∧
    PowerSeries.mk (fun n => (count n : ℤ)) =
      X ^ 5 * (X ^ 2 - X + 1) *
        PowerSeries.invOfUnit ((X - 1) ^ 2 * (X + 1) * (2 * X - 1) ^ 2) 1 ∧
    (count 1 = 0 ∧ count 2 = 0 ∧ count 3 = 0 ∧ count 4 = 0 ∧
      count 5 = 1 ∧ count 6 = 4 ∧ count 7 = 14) ∧
    (∀ n : ℕ, 7 < n →
      (count n : ℤ) = 5 * count (n - 1) - 7 * count (n - 2) - count (n - 3) +
        8 * count (n - 4) - 4 * count (n - 5))
  simp only [count_eq]
  obtain ⟨_, hZero, hSeries, hInitial, _⟩ := A358587.result 0
  exact ⟨hZero, hSeries, hInitial, fun n => (A358587.result n).2.2.2.2⟩
