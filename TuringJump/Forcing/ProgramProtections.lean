module

public import TuringJump.Computability.PartialGuard
public import TuringJump.Forcing.ProtectedOracle
public import TuringJump.Computability.RelativeCode.BoundedEvaluation

/-! # Partial queries to finite lists of relative program indices -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

/-- The real determined by the output-one predicate of an actual program. -/
noncomputable def programReal (B : Set Nat) (r n : Nat) : Bool := by
  classical exact decide (1 ∈ RelativeCode.evalNat (oracle B) r n)

/-- Only listed programs, at every input, are required to terminate. -/
def ProgramsTotal (B : Set Nat) (codes : List Nat) : Prop :=
  ∀ r ∈ codes, ∀ n, (RelativeCode.evalNat (oracle B) r n).Dom

/-- Partial tuple query. Invalid program indices may diverge in component columns. -/
noncomputable def query (B : Set Nat) (p : List Nat × Nat) : Part Nat :=
  if p.2.unpair.1 = 0 then Part.some (if p.2.unpair.2 < p.1.length then 1 else 0)
  else if p.2.unpair.1 - 1 < p.1.length then
    (RelativeCode.evalNat (oracle B) (p.1.getD (p.2.unpair.1 - 1) 0)
      p.2.unpair.2).bind (fun y => Part.some (if y = 1 then 1 else 0))
  else Part.some 0

/-- Uniform in both the entire list of indices and the query address. -/
theorem recursiveIn_query (B : Set Nat) : RecursiveIn {oracle B} (query B) := by
  have hcol : Primrec (fun p : List Nat × Nat => p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp .snd)
  have hbit : Primrec (fun p : List Nat × Nat => p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp .snd)
  have hidx := Primrec.nat_sub.comp hcol (Primrec.const 1)
  have hlen : Primrec (fun p : List Nat × Nat => p.1.length) :=
    Primrec.list_length.comp .fst
  have hcode := (Primrec.list_getD 0).comp Primrec.fst hidx
  have ha := Primrec₂.natPair.comp hcode hbit
  have he : RecursiveIn {oracle B} (fun p : List Nat × Nat =>
      RelativeCode.evalNat (oracle B) (p.1.getD (p.2.unpair.1 - 1) 0) p.2.unpair.2) :=
    by
      unfold oracle
      simpa only [Nat.unpair_pair] using
      recursiveIn_comp (RecursiveIn.iff_nat.mpr
        (RelativeCode.evalNat_recursiveIn_uniform_total (characteristic B))) ha.computableIn
  have hout : Primrec (fun p : (List Nat × Nat) × Nat => if p.2 = 1 then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp .snd (.const 1)) (.const 1) (.const 0)
  have hm := recursiveIn_bind he (g := fun _ y => Part.some (if y = 1 then 1 else 0))
    hout.computableIn
  have hi := recursiveIn_guard_tot hm
    (Primrec.nat_lt.comp hidx hlen).decide.computableIn
    (Primrec.const 0).computableIn
  have hz : Primrec (fun p : List Nat × Nat => if p.2.unpair.2 < p.1.length then 1 else 0) :=
    Primrec.ite (Primrec.nat_lt.comp hbit hlen) (.const 1) (.const 0)
  have hr' := recursiveIn_guard_tot hi
    (Primrec.not.comp ((Primrec.eq.comp hcol (.const 0)).decide)).computableIn hz.computableIn
  exact hr'.of_eq (by intro p; simp [query])

/-- On valid lists the partial algorithm is exactly the tuple characteristic oracle. -/
theorem query_eq_some (B : Set Nat) (codes : List Nat) (ht : ProgramsTotal B codes)
    (address : Nat) : query B (codes,address) =
      Part.some (characteristic (tupleOracle (codes.map (programReal B))) address) := by
  classical
  have hp := Nat.pair_unpair address
  generalize address.unpair.1 = col, address.unpair.2 = n at hp
  rw [← hp]
  cases col with
  | zero => simp [query, characteristic, tupleOracle]
  | succ i =>
    by_cases hi : i < codes.length
    · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (ht codes[i] (List.getElem_mem hi) n)
      have he := Part.eq_some_iff.mpr hy
      simp [query, hi, List.getD, he,
        characteristic, tupleOracle, tupleComponent, List.getElem?_map,
        programReal]
      simp only [eq_comm]
    · simp [query, hi, characteristic, tupleOracle, tupleComponent]


end TuringJump.Forcing
