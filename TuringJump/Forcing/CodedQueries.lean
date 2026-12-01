module

public import TuringJump.Forcing.ProgramProtections
public import TuringJump.Computability.PartialGuard

/-! # Query the current protected tuple together with the coding real -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

/-- Append A to a tuple represented by programs in B. The runtime may be partial
on invalid stored programs; it is uniform in the whole list of indices. -/
noncomputable def queryAppendReal (A B : Set Nat) (p : List Nat × Nat) : Part Nat :=
  if p.2.unpair.1 = 0 then Part.some (if p.2.unpair.2 < p.1.length + 1 then 1 else 0)
  else if p.2.unpair.1 - 1 < p.1.length then query B p
  else Part.some (if p.2.unpair.1 - 1 = p.1.length then characteristic A p.2.unpair.2 else 0)

theorem recursiveIn_queryAppendReal (A B : Set Nat) :
    RecursiveIn {oracle (setJoin A B)} (queryAppendReal A B) := by
  let O : Set (Nat →. Nat) := {oracle (setJoin A B)}
  have hcol : Primrec (fun p : List Nat × Nat => p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp .snd)
  have hbit : Primrec (fun p : List Nat × Nat => p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp .snd)
  have hi := Primrec.nat_sub.comp hcol (Primrec.const 1)
  have hlen : Primrec (fun p : List Nat × Nat => p.1.length) := Primrec.list_length.comp .fst
  have hA : ComputableIn O (fun p : List Nat × Nat => characteristic A p.2.unpair.2) :=
    computableIn_comp_general (f := characteristic A) (setReducible_setJoin_left A B) hbit.computableIn
  have hg : ComputableIn O (fun p : List Nat × Nat =>
      if p.2.unpair.1 - 1 = p.1.length then characteristic A p.2.unpair.2 else 0) := by
    have hh := computableIn_cond_general (Primrec.eq.comp hi hlen).decide.computableIn hA
      (Primrec.const 0).computableIn
    apply hh.of_eq
    intro p
    by_cases he : p.2.unpair.1 - 1 = p.1.length <;> simp [he]
  have hq : RecursiveIn O (query B) :=
    recursiveIn_of_setReducible (setReducible_setJoin_right A B) (recursiveIn_query B)
  have hin := recursiveIn_guard_tot hq (Primrec.nat_lt.comp hi hlen).decide.computableIn hg
  have hhead : Primrec (fun p : List Nat × Nat =>
      if p.2.unpair.2 < p.1.length + 1 then (1 : Nat) else 0) :=
    Primrec.ite (Primrec.nat_lt.comp hbit (Primrec.succ.comp hlen)) (.const 1) (.const 0)
  have h := recursiveIn_guard_tot hin (Primrec.eq.comp hcol (.const 0)).not.decide.computableIn
    hhead.computableIn
  apply h.of_eq
  intro p
  by_cases hc : p.2.unpair.1 = 0 <;> simp [queryAppendReal,hc]

/-- Valid reachable states yield exactly the intended actual oracle. -/
theorem queryAppendReal_eq_some (A B : Set Nat) (codes : List Nat)
    (ht : ProgramsTotal B codes) (address : Nat) :
    queryAppendReal A B (codes,address) =
      Part.some (characteristic
        (tupleOracle (codes.map (programReal B) ++ [characteristicReal A])) address) := by
  classical
  rw [← Nat.pair_unpair address]
  generalize address.unpair.1 = col, address.unpair.2 = n
  cases col with
  | zero => simp [queryAppendReal,characteristic,tupleOracle]
  | succ i =>
    by_cases hi : i < codes.length
    · rw [queryAppendReal, ite_eq_right (by simp), ite_eq_left (by simpa using hi), query_eq_some B codes ht]
      congr 1
      simp [characteristic,tupleOracle,tupleComponent,List.getElem?_append,hi]
    · by_cases he : i = codes.length
      · subst i
        simp [queryAppendReal,characteristic,tupleOracle,tupleComponent,
          List.getElem?_append,characteristicReal]
      · have hg : codes.length < i := by omega
        have hsub : ([characteristicReal A] : List Real).length ≤ i - codes.length := by
          simp only [List.length_singleton]
          omega
        simp [queryAppendReal,hi,he,characteristic,tupleOracle,tupleComponent,
          List.getElem?_append,List.getElem?_eq_none hsub]

/-- The joined oracle expected by the fixed coding-extension program. -/
noncomputable def queryJoinTuple (A B : Set Nat) (p : List Nat × Nat) : Part Nat :=
  if p.2.bodd then query B (p.1,p.2.div2) else Part.some (characteristic A p.2.div2)

theorem recursiveIn_queryJoinTuple (A B : Set Nat) :
    RecursiveIn {oracle (setJoin A B)} (queryJoinTuple A B) := by
  have ha : Primrec (fun p : List Nat × Nat => (p.1,p.2.div2)) :=
    Primrec.fst.pair (Primrec.nat_div2.comp .snd)
  have hq := recursiveIn_comp
    (recursiveIn_of_setReducible (setReducible_setJoin_right A B) (recursiveIn_query B))
    ha.computableIn
  have hA : ComputableIn {oracle (setJoin A B)}
      (fun p : List Nat × Nat => characteristic A p.2.div2) :=
    computableIn_comp_general (f := characteristic A)
    (setReducible_setJoin_left A B) (Primrec.nat_div2.comp Primrec.snd).computableIn
  exact recursiveIn_guard_tot hq (Primrec.nat_bodd.comp Primrec.snd).computableIn hA

theorem queryJoinTuple_eq_some (A B : Set Nat) (codes : List Nat)
    (ht : ProgramsTotal B codes) (address : Nat) :
    queryJoinTuple A B (codes,address) =
      Part.some (characteristic (setJoin A (tupleOracle (codes.map (programReal B)))) address) := by
  rw [queryJoinTuple,characteristic_setJoin]
  cases address.bodd <;> simp [query_eq_some B codes ht]

end TuringJump.Forcing
