module

import TuringJump.Forcing.StageUnion
import TuringJump.Forcing.JumpRecovery
public import TuringJump.Degrees.Join
public import TuringJump.Computability.Jump

/-! # The realized relativized Shore–Slaman forcing theorem at n = 2

The witness is the classical join of X with the code of the actual constructed
functional. No forcing or generic object is assumed.
-/

@[expose] public section

namespace TuringJump

open Forcing

/-- Source Theorem 2.1 at the double jump, relativized to X. Both original
upper bounds are realized by the same classical set witness. -/
theorem exists_doubleJump_below_join (X A : Set Nat)
    (hnot : ¬ SetReducible A (setJump X)) :
    ∃ G : Set Nat, SetReducible X G ∧
      SetReducible (setJump (setJump G)) (setJoin A G) ∧
      SetReducible (setJump (setJump G)) (setJoin A (setJump (setJump X))) := by
  obtain ⟨p,hp,bit,hcode,hrecords⟩ := exists_actual_stage_union A X
    (fun p => RelativeSchedule.table X p.1 p.2.1 p.2.2)
    (RelativeSchedule.computableIn_table X) hnot
  let H := (Condition.sequenceUnion p hp).functionalCode
  let G := setJoin X H
  have hrec : SetReducible (setJump (setJump G)) (setJoin H A) :=
    doubleJump_reducible_of_stage_records X A p hp bit
      (fun n => (hrecords n).1) (fun n => (hrecords n).2)
  refine ⟨G,setReducible_setJoin_left X H,?_,?_⟩
  · exact SetReducible.trans hrec (setJoin_reducible
      (SetReducible.trans (setReducible_setJoin_right X H) (setReducible_setJoin_right A G))
      (setReducible_setJoin_left A G))
  · exact SetReducible.trans hrec
      (setJoin_reducible hcode (setReducible_setJoin_left A (setJump (setJump X))))

end TuringJump
