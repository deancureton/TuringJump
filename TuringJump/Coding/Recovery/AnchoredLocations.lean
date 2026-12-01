module

public import TuringJump.Coding.Effective.Recovery

/-! # Fixed-anchor split enumeration for effective recovery

Selected witnesses need not be enumerable in the smaller oracle. The entire
fixed-anchor location set is enumerable there. A separate finite uncommitted
split query must prove that every member lies in a committed column.
-/

@[expose] public section
namespace TuringJump.Coding

def partialLocations (B : Set ℕ) (d e : ℕ) (base : List Bool) : Set ℕ :=
  {r | ∃ n, ∃ s t : List Bool, ∃ u v,
    wordExtends s base ∧ wordExtends t base ∧ t.length = s.length ∧
    u ∈ RelativeCode.evalNat (partialColumnOracle B d s) e n ∧
    v ∈ RelativeCode.evalNat (partialColumnOracle B d t) e n ∧ u ≠ v ∧
    oneBitDifference s.length (wordBits s) (wordBits t) r}


theorem partialLocations_eq_Locations {B Y : Set ℕ} {d : ℕ}
    (hd : ∀ n, RelativeCode.evalNat (oracle B) d n = oracle Y n)
    (e : ℕ) (base : List Bool) :
    partialLocations B d e base = Locations Y (RelativeCode.ofNat e) base := by
  simp only [partialLocations,Locations,partialColumnOracle_eq_partialJoinOracle hd,
    RelativeCode.evalNat]


theorem finiteUncommittedSplit_iff_partialLocations (B : Set ℕ) (A : ℕ → Set ℕ)
    (p : UncommittedParameters) :
    finiteUncommittedSplit B A p ↔
      ∃ r ∈ partialLocations B p.1 p.2.2 p.2.1.1,
        ¬ (r.unpair.1 < p.2.1.2.2 ∧ r.unpair.2 ∈ A r.unpair.1) := by
  constructor
  · rintro ⟨n,s,t,r,hs,ht,hlen,hd,⟨u,v,hu,hv,hne⟩,hc⟩
    exact ⟨r,⟨n,s,t,u,v,hs,ht,hlen,hu,hv,hne,hd⟩,hc⟩
  · rintro ⟨r,⟨n,s,t,u,v,hs,ht,hlen,hu,hv,hne,hd⟩,hc⟩
    exact ⟨n,s,t,r,hs,ht,hlen,hd,⟨u,v,hu,hv,hne⟩,hc⟩

/-- The actual total query's None answer, not an assumed convergence-density property, proves
containment of the entire Y-enumerable location set. -/
theorem uncommittedSplitResult_none_Locations_committed
    {B Y : Set ℕ} {A : ℕ → Set ℕ} {p : UncommittedParameters}
    (hd : ∀ n, RelativeCode.evalNat (oracle B) p.1 n = oracle Y n)
    (hnone : uncommittedSplitResult B A p = none) :
    ∀ r ∈ Locations Y (RelativeCode.ofNat p.2.2) p.2.1.1,
      r.unpair.1 < p.2.1.2.2 ∧ r.unpair.2 ∈ A r.unpair.1 := by
  have hno := (uncommittedSplitResult_eq_none_iff B A p).mp hnone
  rw [finiteUncommittedSplit_iff_partialLocations] at hno
  rw [partialLocations_eq_Locations hd] at hno
  intro r hr
  by_contra hc
  exact hno ⟨r,hr,hc⟩

theorem exists_column_reducible_of_no_uncommitted_result
    {B Y : Set ℕ} {A : ℕ → Set ℕ} {p : UncommittedParameters}
    (hd : ∀ n, RelativeCode.evalNat (oracle B) p.1 n = oracle Y n)
    (hnone : uncommittedSplitResult B A p = none)
    (hinf : (Locations Y (RelativeCode.ofNat p.2.2) p.2.1.1).Infinite)
    (hintro : ∀ i < p.2.1.2.2, ∀ J : Set ℕ,
      J ⊆ A i → J.Infinite → SetReducible (A i) J) :
    ∃ i < p.2.1.2.2, SetReducible (A i) Y :=
  exists_column_reducible_of_infinite_relativeRE A p.2.1.2.2
    (relativeRE_Locations Y _ _) hinf
    (uncommittedSplitResult_none_Locations_committed hd hnone) hintro

end TuringJump.Coding
