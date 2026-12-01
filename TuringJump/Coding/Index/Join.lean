module

public import TuringJump.Coding.Index.Presentation
public import TuringJump.Computability.RelativeCode.Join

/-! # Uniform joins of actual program indices

The arithmetic selector chooses one index before calling the fixed interpreter.
Thus even malformed or partial indices require no totality test, and the index
map is independent of the oracle. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

open RelativeCode

def joinArgs (q : ℕ) : ℕ :=
  Nat.pair (bif q.unpair.2.bodd then q.unpair.1.unpair.2 else q.unpair.1.unpair.1)
    q.unpair.2.div2

theorem primrec_joinArgs : Primrec joinArgs := by
  have hl := Primrec.fst.comp Primrec.unpair
  have hr := Primrec.snd.comp Primrec.unpair
  exact Primrec₂.natPair.comp
    (Primrec.cond (Primrec.nat_bodd.comp hr)
      ((Primrec.snd.comp Primrec.unpair).comp hl)
      ((Primrec.fst.comp Primrec.unpair).comp hl))
    (Primrec.nat_div2.comp hr)

/-- The same interpreter and selector are used for every oracle and pair of indices. -/
noncomputable def joinCode : RelativeCode :=
  comp cU (ofPrimrec primrec_joinArgs)

/-- A primitive recursive map of two arbitrary program indices to their even/odd join. -/
noncomputable def joinIndex (p : ℕ × ℕ) : ℕ :=
  Encodable.encode (comp joinCode
    (pair (const (Nat.pair p.1 p.2)) (pair left right)))

theorem primrec_joinIndex : Primrec joinIndex := by
  unfold joinIndex
  simp only [encode_comp, encode_pair]
  exact primrec_compIndex.comp (.const _) (primrec_pairIndex.comp
    (primrec_encode_const.comp Primrec₂.natPair) (.const _))

/-- Exact lazy semantics, without any well-formedness or totality guards. -/
theorem evalNat_joinIndex (Y : Set ℕ) (e f n : ℕ) :
    evalNat (oracle Y) (joinIndex (e,f)) n =
      (bif n.bodd then evalNat (oracle Y) f n.div2
       else evalNat (oracle Y) e n.div2) := by
  simp only [joinIndex, evalNat, ofNat_encode, eval, eval_const]
  simp [Seq.seq, Part.bind_eq_bind]
  simp only [joinCode, eval, eval_ofPrimrec, Part.bind_eq_bind, Part.bind_some]
  rw [show oracle Y = (fun n => Part.some (characteristic Y n)) from rfl, eval_cU]
  simp only [joinArgs, Nat.unpair_pair]
  cases n.bodd <;> rfl

theorem totalBinary_joinIndex (Y : Set ℕ) (e f : ℕ)
    (he : TotalBinary Y e) (hf : TotalBinary Y f) :
    TotalBinary Y (joinIndex (e,f)) := by
  intro n
  rw [evalNat_joinIndex]
  cases n.bodd
  · exact he n.div2
  · exact hf n.div2

/-- The output-one set is exactly the classical set join, even for partial programs. -/
theorem indexedSet_joinIndex (Y : Set ℕ) (e f : ℕ) :
    indexedSet Y (joinIndex (e,f)) = setJoin (indexedSet Y e) (indexedSet Y f) := by
  ext n
  simp only [indexedSet, Set.mem_ofPred_eq, evalNat_joinIndex, setJoin]
  cases n.bodd <;> rfl

end TuringJump.Coding
