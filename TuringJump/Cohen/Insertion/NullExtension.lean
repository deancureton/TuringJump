module

public import TuringJump.Cohen.Insertion.Alignment

/-! Finite all-false mask extensions consume no new source bits. -/

@[expose] public section
namespace TuringJump.CohenInsertion.InputConstraint
open Coding

/-- Append arbitrary output using only filler bits, preserving the source verbatim. -/
def nullExtend (p : InputConstraint) (t : List Bool) : InputConstraint :=
  ⟨p.mask ++ List.replicate t.length false, p.source, p.filler ++ t⟩

@[simp] theorem nullExtend_source (p : InputConstraint) (t : List Bool) :
    (p.nullExtend t).source = p.source := rfl

theorem nullExtend_extends (p : InputConstraint) (t : List Bool) :
    (p.nullExtend t).Extends p :=
  ⟨wordExtends_append _ _, wordExtends_refl _, wordExtends_append _ _⟩

@[simp] theorem nullExtend_ones (p : InputConstraint) (t : List Bool) :
    (p.nullExtend t).ones = p.ones := by
  simp [ones_eq_countP, nullExtend, List.countP_append, List.countP_replicate]

theorem nullExtend_aligned (p : InputConstraint) (ha : p.Aligned) (t : List Bool) :
    (p.nullExtend t).Aligned := by
  have hb : p.ones ≤ p.mask.length := prefixCount_le _ _
  rw [Aligned, nullExtend_ones]
  simp only [nullExtend, List.length_append, List.length_replicate]
  constructor
  · exact ha.1
  · rw [ha.2]; omega

/-- The auxiliary zero alternative supplies a completion; its extra source bit
is unnecessary for the null extension, whose source remains exactly `p.source`. -/
theorem nullExtend_output (p : InputConstraint) (ha : p.Aligned) (t : List Bool) :
    (p.nullExtend t).output = p.output ++ t := by
  let q := p.zerosAlternative t
  have hq := q.realizable
  have hn : (p.nullExtend t).Realizes (wordBits q.source) q.stream := by
    refine ⟨WordPrefix_mono hq.1 (wordExtends_append _ _), hq.2.1, hq.2.2⟩
  have ha' := nullExtend_aligned p ha t
  have h₁ := (p.nullExtend t).forces_output ha'.1.ge ha'.2.ge hn
  have h₂ := zerosAlternative_forces p ha t hq
  apply List.ext_getElem (by simp [nullExtend])
  intro i hi hj
  have he := (h₁ i hi).symm.trans (h₂ i hj)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj] using he


/-- Complement only the source; mask and filler are shared. -/
def complementSource (p : InputConstraint) : InputConstraint :=
  ⟨p.mask, p.source.map Bool.not, p.filler⟩

@[simp] theorem complementSource_aligned (p : InputConstraint) :
    p.complementSource.Aligned ↔ p.Aligned := by
  simp [Aligned, ones_eq_countP, complementSource]

@[simp] theorem complementSource_nullExtend (p : InputConstraint) (t : List Bool) :
    (p.nullExtend t).complementSource = p.complementSource.nullExtend t := rfl


end TuringJump.CohenInsertion.InputConstraint
