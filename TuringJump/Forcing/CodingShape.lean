module

public import TuringJump.Forcing.CodingExtension

/-! # Exact shape of actual coding extensions

These results concern members of the executable search, including its validity
check and empty decoding fallback. No validity premise on the input code is used.
-/

@[expose] public section

namespace TuringJump.Forcing.CodingExtension

/-- The actual algorithm adds exactly one fresh axiom along the coding real,
with use strictly longer than every old use. The input is the least undefined
input of the old functional. -/
theorem coding_extend_shape (A : Set Nat) (L : List Real) (p : Nat × Bool) (q : Nat)
    (hq : q ∈ extend A L p) :
    ∃ n σ,
      n ∈ firstUndefinedSearch A p.1 ∧
      InitialSegment σ (characteristicReal A) ∧
      (FiniteFunctional.functionalOfNat q).axioms =
        insert (⟨n,p.2,σ⟩ : Axiom) (FiniteFunctional.functionalOfNat p.1).axioms ∧
      (⟨n,p.2,σ⟩ : Axiom) ∉ (FiniteFunctional.functionalOfNat p.1).axioms ∧
      (∀ a ∈ (FiniteFunctional.functionalOfNat p.1).axioms, a.use.length < σ.length) ∧
      (∀ X ∈ L, ¬ InitialSegment σ X) := by
  obtain ⟨n,hn,hout⟩ := Part.mem_bind_iff.mp hq
  obtain ⟨c,hc,hcode⟩ := (Part.mem_map_iff _).mp hout
  obtain ⟨hbound,hprefix,havoid⟩ :=
    separatingPrefixSearch_spec A L (oldUseBound p.1) c hc
  have hqc : q = Encodable.encode (FiniteFunctional.enumerationList p.1 ++
      [(⟨n,p.2,(decodeList (α := Bool)) c⟩ : Axiom)]) := hcode.symm
  let l := FiniteFunctional.enumerationList p.1 ++ [(⟨n,p.2,(decodeList (α := Bool)) c⟩ : Axiom)]
  have hv : FiniteFunctional.ValidList l := by
    by_contra h
    have hempty : FiniteFunctional.functionalOfNat q = FiniteFunctional.empty := by
      rw [hqc]
      simp only [FiniteFunctional.functionalOfNat, FiniteFunctional.decodedList,
        Encodable.encodek, Option.getD_some]
      exact dite_eq_right h
    obtain ⟨m,σ,_,_,heval,_,_⟩ := extend_spec A L p q hq
    simp [hempty, FiniteFunctional.Evaluates, FiniteFunctional.empty] at heval
  have hshape : (FiniteFunctional.functionalOfNat q).axioms =
      insert (⟨n,p.2,(decodeList (α := Bool)) c⟩ : Axiom) (FiniteFunctional.functionalOfNat p.1).axioms := by
    rw [hqc, FiniteFunctional.functionalOfNat_encode _ hv]
    simp [FiniteFunctional.ofList, FiniteFunctional.functionalOfNat_axioms, l]
  refine ⟨n,(decodeList (α := Bool)) c,hn,hprefix,hshape,?_,?_,havoid⟩
  · intro ha
    exact ((mem_firstUndefinedSearch_iff A p.1 n).mp hn).1 p.2
      ⟨_,ha,rfl,rfl,hprefix⟩
  · intro a ha
    exact lt_of_lt_of_le (use_lt_oldUseBound p.1 a ha) hbound

/-- On the coding real the only new evaluation is the requested bit at the
least previously undefined input. -/
theorem coding_extend_evaluates_iff (A : Set Nat) (L : List Real)
    (p : Nat × Bool) (q : Nat) (hq : q ∈ extend A L p) :
    ∃ n, n ∈ firstUndefinedSearch A p.1 ∧ ∀ m v,
      (FiniteFunctional.functionalOfNat q).Evaluates (characteristicReal A) m v ↔
        (FiniteFunctional.functionalOfNat p.1).Evaluates (characteristicReal A) m v ∨
        (m = n ∧ v = p.2) := by
  obtain ⟨n,σ,hn,hprefix,hshape,_,_,_⟩ := coding_extend_shape A L p q hq
  refine ⟨n,hn,?_⟩
  intro m v
  constructor
  · rintro ⟨a,ha,hm,hv,huse⟩
    rw [hshape] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inr ⟨hm.symm,hv.symm⟩
    · exact Or.inl ⟨a,ha,hm,hv,huse⟩
  · rintro (⟨a,ha,hm,hv,huse⟩ | ⟨rfl,rfl⟩)
    · exact ⟨a, hshape ▸ Finset.mem_insert_of_mem ha, hm,hv,huse⟩
    · exact ⟨_,hshape ▸ Finset.mem_insert_self _ _,rfl,rfl,hprefix⟩

/-- A coding step grows a domain consisting of the inputs below `n` to exactly
the inputs below `n+1`; consequently its actual coding input is `n`. -/
theorem coding_extend_domain (A : Set Nat) (L : List Real)
    (p : Nat × Bool) (q n : Nat) (hq : q ∈ extend A L p)
    (hdom : ∀ m, (∃ v, (FiniteFunctional.functionalOfNat p.1).Evaluates
      (characteristicReal A) m v) ↔ m < n) :
    n ∈ firstUndefinedSearch A p.1 ∧
      ∀ m, (∃ v, (FiniteFunctional.functionalOfNat q).Evaluates
        (characteristicReal A) m v) ↔ m < n + 1 := by
  have hn : n ∈ firstUndefinedSearch A p.1 := by
    apply (mem_firstUndefinedSearch_iff A p.1 n).mpr
    refine ⟨?_,fun m hm => (hdom m).mpr hm⟩
    intro v hv
    have := (hdom n).mp ⟨v,hv⟩
    omega
  obtain ⟨k,hk,heval⟩ := coding_extend_evaluates_iff A L p q hq
  have heq : k = n := Part.mem_unique hk hn
  subst k
  refine ⟨hn,?_⟩
  intro m
  simp only [heval, exists_or, exists_and_left, exists_eq, and_true, hdom]
  omega

end TuringJump.Forcing.CodingExtension
