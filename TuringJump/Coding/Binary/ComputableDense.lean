module

public import TuringJump.Coding.Binary.DenseRequirements
public import TuringJump.Computability.QuantifierJump

/-! Relative Cohen generics meet every dense word family with an actual
relative decision procedure. No effective enumeration of all families is needed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.BinaryGeneric

open Encodable Forcing

attribute [local instance] Classical.propDecidable in
theorem CohenGeneric.meets_computable_dense {A G : Set ℕ} (hG : TuringJump.CohenGeneric A G)
    (D : Set (List Bool)) (hd : Dense D)
    (hD : ComputableIn {oracle A} (fun w : List Bool => decide (w ∈ D))) :
    Meets G D := by
  classical
  let W : Set ℕ := {n | (decodeList (α := Bool)) n ∈ D}
  have hc : ComputableIn {oracle A} (fun n : ℕ => decide (n ∈ W)) :=
    computableIn_comp_general hD (primrec_decodeList (α := Bool)).computableIn
  have hv : Primrec (fun b : Bool => bif b then (1 : ℕ) else 0) := Primrec.dom_bool _
  have hr : SetReducible W A := by
    apply (computableIn_comp_general hv.computableIn hc).of_eq
    intro n
    simp [oracle, characteristic]
  rcases hG W (RelativeRE.of_reducible hr) with ⟨n,hn⟩ | ⟨σ,hσ,ha⟩
  · exact ⟨n,by simpa [W,decodeList] using hn⟩
  · obtain ⟨τ,hστ,hτ⟩ := hd σ
    exact False.elim (ha τ hστ (by simpa [W,decodeList] using hτ))

end TuringJump.Coding.BinaryGeneric
