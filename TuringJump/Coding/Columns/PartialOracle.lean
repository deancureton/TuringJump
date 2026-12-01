module

public import TuringJump.Computability.Oracle.Finite
public import TuringJump.Computability.PartialGuard
public import TuringJump.Computability.Oracle.Simulation

/-! Finite joins with a dynamically supplied, possibly partial, base program. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- Even addresses run the supplied program; absent odd bits diverge. -/
noncomputable def partialColumnOracle (B : Set ℕ) (d : ℕ) (σ : List Bool)
    (address : ℕ) : Part ℕ :=
  if address.bodd then
    ((σ[address.div2]?).map (fun b => bif b then 1 else 0) : Part ℕ)
  else RelativeCode.evalNat (oracle B) d address.div2

/-- One lazy oracle routine, uniform in program, word and query. -/
theorem recursiveIn_partialColumnOracle (B : Set ℕ) :
    RecursiveIn {oracle B} (fun p : (ℕ × List Bool) × ℕ =>
      partialColumnOracle B p.1.1 p.1.2 p.2) := by
  have hl : Primrec (fun p : (ℕ × List Bool) × ℕ =>
      (p.1.2[p.2.div2]?).map (fun b => bif b then (1 : ℕ) else 0)) :=
    (Primrec.option_map₁ (Primrec.dom_bool _)).comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp .fst) (Primrec.nat_div2.comp .snd))
  have hu := RecursiveIn.iff_nat.mpr
    (RelativeCode.evalNat_recursiveIn_uniform (oracle B) (oracle_dom B))
  have he : RecursiveIn {oracle B} (fun p : (ℕ × List Bool) × ℕ =>
      RelativeCode.evalNat (oracle B) p.1.1 p.2.div2) :=
    (recursiveIn_comp hu (Primrec₂.natPair.comp (Primrec.fst.comp .fst)
      (Primrec.nat_div2.comp .snd)).computableIn).of_eq (by intro p; simp)
  exact recursiveIn_cond_nat (Primrec.nat_bodd.comp Primrec.snd).computableIn
    (recursiveIn_ofOption hl.computableIn) he

/-- A single fixed B-program realizes the routine on encoded data. -/
theorem exists_partialColumnProgram (B : Set ℕ) :
    ∃ c : RelativeCode, ∀ d σ n,
      c.eval (oracle B) (Nat.pair (Nat.pair d (Encodable.encode σ)) n) =
        partialColumnOracle B d σ n := by
  obtain ⟨c,hc⟩ := RelativeCode.exists_code (recursiveIn_partialColumnOracle B)
  refine ⟨c, fun d σ n => ?_⟩
  simpa [Part.map_id'] using congrFun hc (Encodable.encode ((d,σ),n))

noncomputable def partialColumnProgram (B : Set ℕ) : RelativeCode :=
  (exists_partialColumnProgram B).choose

theorem partialColumnProgram_spec (B : Set ℕ) (d : ℕ) (σ : List Bool) (n : ℕ) :
    (partialColumnProgram B).eval (oracle B)
      (Nat.pair (Nat.pair d (Encodable.encode σ)) n) = partialColumnOracle B d σ n :=
  (exists_partialColumnProgram B).choose_spec d σ n

noncomputable def partialColumnIndex (B : Set ℕ) (p : ℕ × List Bool) : ℕ :=
  Encodable.encode (RelativeCode.comp (partialColumnProgram B)
    (.pair (.const (Nat.pair p.1 (Encodable.encode p.2))) .identity))

theorem primrec_partialColumnIndex (B : Set ℕ) : Primrec (partialColumnIndex B) := by
  have hk : Primrec (fun p : ℕ × List Bool =>
      Encodable.encode (RelativeCode.const (Nat.pair p.1 (Encodable.encode p.2)))) :=
    RelativeCode.primrec_encode_const.comp (Primrec₂.natPair.comp .fst (Primrec.encode.comp .snd))
  have hp := RelativeCode.primrec_pairIndex.comp hk
    (.const (Encodable.encode RelativeCode.identity))
  exact (RelativeCode.primrec_compIndex.comp (.const (Encodable.encode (partialColumnProgram B))) hp).of_eq
    (fun p => by simp [partialColumnIndex])

@[simp] theorem evalNat_partialColumnIndex (B : Set ℕ) (d : ℕ) (σ : List Bool) (n : ℕ) :
    RelativeCode.evalNat (oracle B) (partialColumnIndex B (d,σ)) n =
      partialColumnOracle B d σ n := by
  simp only [partialColumnIndex, RelativeCode.evalNat, RelativeCode.ofNat_encode]
  change ((RelativeCode.pair (.const (Nat.pair d (Encodable.encode σ))) .identity).eval
    (oracle B) n).bind ((partialColumnProgram B).eval (oracle B)) = _
  simp only [RelativeCode.eval, RelativeCode.eval_const, RelativeCode.eval_identity]
  simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
  exact partialColumnProgram_spec B d σ n

/-- The side index is dynamic too: substitution is primitive recursive in all
three parameters. Only the fixed compiler code depends on B. -/
noncomputable def partialColumnEvalIndex (B : Set ℕ) (p : (ℕ × List Bool) × ℕ) : ℕ :=
  RelativeCode.substIndex2 (partialColumnIndex B p.1) p.2

theorem primrec_partialColumnEvalIndex (B : Set ℕ) : Primrec (partialColumnEvalIndex B) :=
  RelativeCode.primrec_substIndex2.comp ((primrec_partialColumnIndex B).comp .fst) .snd

@[simp] theorem evalNat_partialColumnEvalIndex (B : Set ℕ) (d : ℕ) (σ : List Bool)
    (e n : ℕ) :
    RelativeCode.evalNat (oracle B) (partialColumnEvalIndex B ((d,σ),e)) n =
      RelativeCode.evalNat (partialColumnOracle B d σ) e n := by
  rw [partialColumnEvalIndex, RelativeCode.evalNat_substIndex2]
  congr 1
  funext address
  exact evalNat_partialColumnIndex B d σ address


end TuringJump.Coding
