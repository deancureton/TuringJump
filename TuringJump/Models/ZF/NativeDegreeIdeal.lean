module

public import TuringJump.Models.ZF.JoinClosure
public import TuringJump.Models.ZF.RealDegreeDomain

/-! The actual ideal of all original internal reals and its persistent map extension. -/
@[expose] public section
namespace TuringJump.Models.ZFNativeDegreeIdeal
open FirstOrder FirstOrder.Language

/-- Exactly the degrees of all reals in the original carrier. -/
def nativeDegrees (N : ZFSet) : Set ClassicalDegree :=
  {d | ∃ A : Set ℕ, realSet A ∈ N ∧ ClassicalDegree.ofSet A = d}

/-- No enumeration, extra closure structure, or countability hypothesis is used. -/
noncomputable def nativeIdeal {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N) :
    Order.Ideal ClassicalDegree := by
  refine Order.IsIdeal.toIdeal (I := nativeDegrees N) ⟨?_,?_,?_⟩
  · intro e d hde he
    obtain ⟨B,hB,rfl⟩ := he
    induction d using Quotient.inductionOn with
    | h A => exact ⟨A,ZFOracleComputabilityClosure.reducible_realSet_mem hN hZF hw B hB A hde,rfl⟩
  · exact ⟨ClassicalDegree.ofSet (setTrace (finiteOrdinal 0).value),setTrace (finiteOrdinal 0).value,
      ZFSetClosure.trace_mem hN hZF hw (finiteOrdinal_mem_of_omega_mem hN hw 0),rfl⟩
  · intro d hd e he
    obtain ⟨A,hA,rfl⟩ := hd
    obtain ⟨B,hB,rfl⟩ := he
    exact ⟨ClassicalDegree.ofSet A ⊔ ClassicalDegree.ofSet B,
      ⟨setJoin A B,ZFJoinClosure.setJoin_realSet_mem hN hZF hw A B hA hB,rfl⟩,
      le_sup_left,le_sup_right⟩

@[simp] theorem mem_nativeIdeal {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (d : ClassicalDegree) :
    d ∈ nativeIdeal hN hZF hw ↔ ∃ A : Set ℕ, realSet A ∈ N ∧ ClassicalDegree.ofSet A = d := Iff.rfl

theorem nativeIdeal_jump_closed {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N) :
    ∀ d ∈ nativeIdeal hN hZF hw, ClassicalDegree.jump d ∈ nativeIdeal hN hZF hw := by
  rintro d ⟨A,hA,rfl⟩
  exact ⟨setJump A,ZFOracleComputabilityClosure.jump_realSet_mem hN hZF hw A hA,rfl⟩


/-- External countability of the original carrier suffices; no enumeration is selected. -/
theorem nativeIdeal_countable {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (hc : {x : ZFSet | x ∈ N}.Countable) :
    (nativeIdeal hN hZF hw : Set ClassicalDegree).Countable := by
  apply (hc.image (fun x => ClassicalDegree.ofSet (setTrace x))).mono
  rintro d ⟨A,hA,rfl⟩
  exact ⟨realSet A,hA,by simp only [setTrace_realSet]⟩

/-- The quotient ideal and the full ambient class domain contain exactly the same degrees. -/
theorem degreeObject_mem_iff {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (d : ClassicalDegree) :
    SetDegreeObjects.degreeObject d ∈ ZFRealDegreeDomain.nativeDegreeObjects N ↔
      d ∈ nativeIdeal hN hZF hw := by
  rw [ZFRealDegreeDomain.mem_nativeDegreeObjects]
  constructor
  · rintro ⟨A,hA,he⟩
    exact ⟨A,hA,SetDegreeObjects.degreeObject_injective he⟩
  · rintro ⟨A,hA,rfl⟩
    exact ⟨A,hA,rfl⟩

/-- Full ambient classes retain their representatives by transitivity. -/
theorem realSet_mem_of_degreeObject_mem {N : ZFSet} (hN : N.IsTransitive)
    (A : Set ℕ) (h : SetDegreeObjects.degreeObject (ClassicalDegree.ofSet A) ∈ N) :
    realSet A ∈ N := by
  apply hN _ h
  exact (SetDegreeObjects.mem_degreeClass A _).mpr
    ⟨realSet_subset_omega A,by rw [setTrace_realSet]; exact (ClassicalDegree.ofSet_eq_iff A A).mp rfl⟩

private theorem left_mem_of_pair_mem {N a b : ZFSet} (hN : N.IsTransitive)
    (hp : ZFSet.pair a b ∈ N) : a ∈ N := by
  have hs : ({a} : ZFSet) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
  exact hN _ (hN _ hp hs) (by simp)

/-- Internal membership of the same original canonical graph captures every source degree. -/
theorem le_nativeIdeal_of_canonicalGraph_mem {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hG : canonicalDegreeMapGraph hI rho ∈ N) :
    I ≤ nativeIdeal hN hZF hw := by
  intro d hd
  have hp := hN _ hG ((mem_canonicalDegreeMapGraph hI rho _).mpr ⟨⟨d,hd⟩,rfl⟩)
  have hc := left_mem_of_pair_mem hN hp
  induction d using Quotient.inductionOn with
  | h A => exact ⟨A,realSet_mem_of_degreeObject_mem hN A hc,rfl⟩

/-- One actual persistent map on the entire native ideal, extending the original map.
This is an external extension theorem; internal membership of its graph is not asserted. -/
theorem exists_persistent_native_extension {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (hc : {x : ZFSet | x ∈ N}.Countable)
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho)
    (hz : ClassicalDegree.jump ⊥ ∈ I) (hG : canonicalDegreeMapGraph hI rho ∈ N) :
    ∃ sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw,
      ClassicalDegree.Persistent sigma ∧ ∀ x : I,
        (sigma ⟨x.val,le_nativeIdeal_of_canonicalGraph_mem hN hZF hw hI rho hG x.property⟩).val =
          (rho x).val :=
  hp.exists_persistent_jumpIdeal_extension hz (nativeIdeal hN hZF hw)
    (nativeIdeal_countable hN hZF hw hc)
    (le_nativeIdeal_of_canonicalGraph_mem hN hZF hw hI rho hG)
    (nativeIdeal_jump_closed hN hZF hw)

end TuringJump.Models.ZFNativeDegreeIdeal
