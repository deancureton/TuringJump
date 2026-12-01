module

public import TuringJump.Degrees.CountableLowerCone
public import TuringJump.Degrees.Jump
public import TuringJump.Degrees.Computable

/-! Actual countable jump ideals preserved by an arbitrary degree automorphism. This constructs
persistent restrictions of a given global automorphism. It does not extend an arbitrary partial
automorphism globally or invoke set forcing. -/

@[expose] public section
namespace TuringJump.ClassicalDegree

private def invariantStep (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) : Set ClassicalDegree :=
  S ∪ (⋃ x ∈ S, Set.Iic x) ∪ Set.image2 (· ⊔ ·) S S ∪ jump '' S ∪ pi '' S ∪ pi.symm '' S

private theorem countable_invariantStep (pi : ClassicalDegree ≃o ClassicalDegree)
    {S : Set ClassicalDegree} (hS : S.Countable) : (invariantStep pi S).Countable :=
  ((((hS.union (hS.biUnion fun x _ => countable_Iic x)).union
    (hS.image2 hS (· ⊔ ·))).union (hS.image jump)).union (hS.image pi)).union (hS.image pi.symm)

private def invariantStage (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) : ℕ → Set ClassicalDegree
  | 0 => S ∪ {⊥}
  | n+1 => invariantStep pi (invariantStage pi S n)

private theorem stage_subset (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) (n : ℕ) : invariantStage pi S n ⊆ invariantStage pi S (n+1) :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))

private theorem stage_mono (pi : ClassicalDegree ≃o ClassicalDegree) (S : Set ClassicalDegree) :
    Monotone (invariantStage pi S) := monotone_nat_of_le_succ (stage_subset pi S)

/-- One explicit closure sequence adjoins lower cones, joins, jumps and both
images. No commutation of pi with jump is assumed. -/
private def automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) : Set ClassicalDegree := ⋃ n, invariantStage pi S n

private theorem countable_automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    {S : Set ClassicalDegree} (hS : S.Countable) : (automorphismClosure pi S).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact hS.union (Set.countable_singleton _)
  | succ n ih => exact countable_invariantStep pi ih

private theorem subset_automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) : S ⊆ automorphismClosure pi S :=
  fun _ h => Set.mem_iUnion.mpr ⟨0,Or.inl h⟩

private theorem bot_mem_automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) : ⊥ ∈ automorphismClosure pi S :=
  Set.mem_iUnion.mpr ⟨0,Or.inr rfl⟩

private theorem isLowerSet_automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) : IsLowerSet (automorphismClosure pi S) := by
  intro x y hyx hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))⟩
  exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hn,hyx⟩⟩

private theorem sup_mem_automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    {S : Set ClassicalDegree} {x y : ClassicalDegree}
    (hx : x ∈ automorphismClosure pi S) (hy : y ∈ automorphismClosure pi S) :
    x ⊔ y ∈ automorphismClosure pi S := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨max n m+1,Or.inl (Or.inl (Or.inl (Or.inr ?_)))⟩
  exact ⟨x,stage_mono pi S (Nat.le_max_left n m) hn,
    y,stage_mono pi S (Nat.le_max_right n m) hm,rfl⟩

private theorem jump_mem_automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    {S : Set ClassicalDegree} {x : ClassicalDegree} (hx : x ∈ automorphismClosure pi S) :
    jump x ∈ automorphismClosure pi S := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inl (Or.inr ⟨x,hn,rfl⟩))⟩

private theorem apply_mem_automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    {S : Set ClassicalDegree} {x : ClassicalDegree} (hx : x ∈ automorphismClosure pi S) :
    pi x ∈ automorphismClosure pi S := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr ⟨x,hn,rfl⟩)⟩

private theorem symm_apply_mem_automorphismClosure (pi : ClassicalDegree ≃o ClassicalDegree)
    {S : Set ClassicalDegree} {x : ClassicalDegree} (hx : x ∈ automorphismClosure pi S) :
    pi.symm x ∈ automorphismClosure pi S := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inr ⟨x,hn,rfl⟩⟩

/-- Restrict the given original automorphism to the actual invariant closure. -/
private def automorphismClosureRestriction (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) : automorphismClosure pi S ≃o automorphismClosure pi S where
  toFun x := ⟨pi x,apply_mem_automorphismClosure pi x.2⟩
  invFun x := ⟨pi.symm x,symm_apply_mem_automorphismClosure pi x.2⟩
  left_inv x := by ext; exact pi.symm_apply_apply x
  right_inv x := by ext; exact pi.apply_symm_apply x
  map_rel_iff' := pi.map_rel_iff

/-- Actual countable invariant jump ideals for every original countable family,
including the empty family. -/
theorem exists_countable_invariant_jumpIdeal (pi : ClassicalDegree ≃o ClassicalDegree)
    (S : Set ClassicalDegree) (hS : S.Countable) :
    ∃ I : Set ClassicalDegree, I.Countable ∧ S ⊆ I ∧ ⊥ ∈ I ∧ IsLowerSet I ∧
      (∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) ∧ (∀ x ∈ I, jump x ∈ I) ∧
      ∃ rho : I ≃o I, ∀ x : I, (rho x).val = pi x := by
  exact ⟨automorphismClosure pi S,countable_automorphismClosure pi hS,
    subset_automorphismClosure pi S,bot_mem_automorphismClosure pi S,
    isLowerSet_automorphismClosure pi S,fun _ hx _ hy => sup_mem_automorphismClosure pi hx hy,
    fun _ hx => jump_mem_automorphismClosure pi hx,automorphismClosureRestriction pi S,
    fun _ => rfl⟩

/-- Every original countable restriction of a given global automorphism extends to an actual
countable invariant jump ideal including any new degree. This is original-universe persistence,
not the global extension theorem. -/
theorem exists_countable_invariant_extension (pi : ClassicalDegree ≃o ClassicalDegree)
    (I : Set ClassicalDegree) (hI : I.Countable) (rho : I ≃o I)
    (hrho : ∀ x : I, (rho x).val = pi x) (d : ClassicalDegree) :
    ∃ (J : Set ClassicalDegree) (hIJ : I ⊆ J), J.Countable ∧ d ∈ J ∧ ⊥ ∈ J ∧
      IsLowerSet J ∧ (∀ x ∈ J, ∀ y ∈ J, x ⊔ y ∈ J) ∧ (∀ x ∈ J, jump x ∈ J) ∧
      ∃ sigma : J ≃o J, (∀ x : J, (sigma x).val = pi x) ∧
        ∀ x : I, (sigma ⟨x.val,hIJ x.property⟩).val = (rho x).val := by
  obtain ⟨J,hJ,hsub,hbot,hlower,hsup,hjump,sigma,hsigma⟩ :=
    exists_countable_invariant_jumpIdeal pi (insert d I) (hI.insert d)
  have hIJ : I ⊆ J := fun x hx => hsub (Set.mem_insert_of_mem d hx)
  refine ⟨J,hIJ,hJ,hsub (Set.mem_insert d I),hbot,hlower,hsup,hjump,sigma,hsigma,?_⟩
  intro x
  exact (hsigma ⟨x.val,hIJ x.property⟩).trans (hrho x).symm

end TuringJump.ClassicalDegree
