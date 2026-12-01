module

public import TuringJump.Models.Arithmetic.ProgramImage

/-! Actual program witnesses for each arithmetic generic. The base fifth jump
is fixed before the generic; the natural index may depend on the generic. -/

@[expose] public section
namespace TuringJump.Models.NativeGenericProgramExistence
open Coding ClassicalDegree

private theorem ofSet_jumpOracle (B : Set ℕ) (n : ℕ) :
    ofSet (jumpOracle n B) = (jump^[n]) (ofSet B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change jump (ofSet (jumpOracle n B)) = _
    rw [ih, Function.iterate_succ_apply']

/-- The arithmetic bound produces a genuine total binary program, without
assuming a representative or an index for the image. -/
theorem exists_indexed_image (J : Order.Ideal ClassicalDegree) (sigma : J ≃o J)
    (z : J) (hz : z.val = jump ⊥) (B Y : Set ℕ)
    (hB : ofSet B = (sigma.symm z).val) (hY : ofSet Y ∈ J)
    (hgen : ArithmeticallyCohenGeneric B Y) :
    ∃ e : ℕ, ∃ X : Set ℕ,
      (∀ n, characteristic X n ∈
        RelativeCode.evalNat (oracle (setJoin (jumpOracle 5 B) Y)) e n) ∧
      ofSet X = (sigma ⟨ofSet Y,hY⟩).val := by
  obtain ⟨X,hX⟩ := Quotient.exists_rep (sigma ⟨ofSet Y,hY⟩).val
  change ofSet X = (sigma ⟨ofSet Y,hY⟩).val at hX
  have hb := idealAutomorphism_le_fifthJump (J : Set ClassicalDegree)
    (fun _ _ h hy => J.lower h hy) (fun _ hx _ hy => J.sup_mem hx hy)
    sigma z hz ⟨ofSet Y,hY⟩
  rw [← hX, ← hB, sup_comm] at hb
  change ofSet X ≤ (jump^[5]) (ofSet (setJoin B Y)) at hb
  rw [← ofSet_jumpOracle (setJoin B Y) 5] at hb
  have hr : SetReducible X (setJoin (jumpOracle 5 B) Y) :=
    (show SetReducible X (jumpOracle 5 (setJoin B Y)) from hb).trans
      (hgen.iteratedJump_join_equivalent 5).1
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hr
  refine ⟨e,X,?_,hX⟩
  intro n
  rw [he]
  exact Part.mem_some _

open FirstOrder FirstOrder.Language
open ZFNativeDegreeIdeal

/-- For the exact full native graph, every arithmetic generic has an actual
indexed image, and the computed real belongs to the same original model. -/
theorem exists_native_indexed_image {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw)
    (z : nativeIdeal hN hZF hw) (hz : z.val = jump ⊥)
    (B Y : Set ℕ) (hB : ofSet B = (sigma.symm z).val)
    (hY : realSet Y ∈ N) (hgen : ArithmeticallyCohenGeneric B Y)
    (H : ZFSet) (hGraph : ∀ t : ZFSet, t ∈ H ↔
      ∃ a : nativeIdeal hN hZF hw,
        ZFSet.pair (SetDegreeObjects.degreeObject a.val)
          (SetDegreeObjects.degreeObject (sigma a).val) = t) :
    ∃ e : ℕ, ∃ X : Set ℕ, realSet X ∈ N ∧
      (∀ n, characteristic X n ∈
        RelativeCode.evalNat (oracle (setJoin (jumpOracle 5 B) Y)) e n) ∧
      ofSet X = (sigma ⟨ofSet Y,⟨Y,hY,rfl⟩⟩).val ∧
      ZFSet.pair (SetDegreeObjects.degreeClass Y) (SetDegreeObjects.degreeClass X) ∈ H := by
  obtain ⟨e,X,he,hX⟩ := exists_indexed_image (nativeIdeal hN hZF hw)
    sigma z hz B Y hB ⟨Y,hY,rfl⟩ hgen
  have hXm : realSet X ∈ N := by
    obtain ⟨R,hR,heq⟩ := (sigma ⟨ofSet Y,⟨Y,hY,rfl⟩⟩).property
    exact ZFOracleComputabilityClosure.reducible_realSet_mem hN hZF hw R hR X
      ((ofSet_eq_iff X R).mp (hX.trans heq.symm)).1
  refine ⟨e,X,hXm,he,hX,(hGraph _).mpr ⟨⟨ofSet Y,⟨Y,hY,rfl⟩⟩,?_⟩⟩
  rw [← hX]
  rfl

/-- Literal formula realization at a canonical natural witness. The fifth-jump
input is fixed as `jumpOracle 5 B` before quantifying over the generic Y. -/
theorem exists_programImageFormula {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw)
    (z : nativeIdeal hN hZF hw) (hz : z.val = jump ⊥)
    (B Y : Set ℕ) (hB : ofSet B = (sigma.symm z).val)
    (hBm : realSet B ∈ N) (hY : realSet Y ∈ N)
    (hgen : ArithmeticallyCohenGeneric B Y)
    (H : ZFSet) (hH : H ∈ N) (hGraph : ∀ t : ZFSet, t ∈ H ↔
      ∃ a : nativeIdeal hN hZF hw,
        ZFSet.pair (SetDegreeObjects.degreeObject a.val)
          (SetDegreeObjects.degreeObject (sigma a).val) = t) :
    ∃ e : ℕ, (ProgramImage.programImageFormula (0 : Fin 5) 1 2 3 4).Realize
      ![⟨omega,hw⟩,⟨⟨realSet (jumpOracle 5 B)⟩,
          ZFOracleComputabilityClosure.finiteJump_realSet_mem hN hZF hw B hBm 5⟩,
        ⟨⟨realSet Y⟩,hY⟩,⟨⟨H⟩,hH⟩,
        ZFPrimitiveOracleGraphs.number hN hw e] := by
  obtain ⟨e,X,_,he,_,hg⟩ := exists_native_indexed_image hN hZF hw sigma z hz
    B Y hB hY hgen H hGraph
  refine ⟨e,?_⟩
  apply (ProgramImage.programImageFormula_iff hN hZF (0 : Fin 5) 1 2 3 4
    _ rfl (jumpOracle 5 B) Y rfl rfl e rfl).mpr
  exact ⟨X,he,hg⟩

end TuringJump.Models.NativeGenericProgramExistence
