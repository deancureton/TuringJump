module

public import TuringJump.Coding.Priority.Schedule

/-! Joint oracle computability of the actual finite priority scheduler. The only
relative hypothesis is joint computability of its total service function. -/

@[expose] public section
namespace TuringJump.Coding

theorem primrec_withCommitment : Primrec₂ withCommitment :=
  (Primrec.fst.comp .fst).pair
    ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair .snd)

private theorem primrec_priorityFilter :
    Primrec (fun p : ℕ × List ℕ => p.2.filter (fun k => k < p.1)) := by
  have h := Primrec.listFilterMap (Primrec.snd : Primrec (fun p : ℕ × List ℕ => p.2))
    (Primrec.ite (Primrec.nat_lt.comp .snd (Primrec.fst.comp .fst))
      (Primrec.option_some.comp .snd) (.const none)).to₂
  exact h.of_eq fun p => by
    induction p.2 with
    | nil => rfl
    | cons a l ih => by_cases ha : a < p.1 <;> simp [ha, ih]

private theorem primrec_priorityMem : PrimrecRel (fun (t : ℕ) (l : List ℕ) => t ∈ l) := by
  have h := (Primrec.eq (α := ℕ)).exists_mem_list
  exact (h.comp .snd .fst).of_eq (by simp)

private def roundOutput (p : (ℕ × PriorityRoundState) × (ℕ × RawPairedCondition)) :
    PriorityRoundState :=
  if p.1.2.2.2.isSome then p.1.2
  else if p.1.1 ∈ p.1.2.2.1 then p.1.2
  else if p.2.1 = 0 then (p.2.2,p.1.2.2.1,none)
  else if p.2.1 = 1 then (p.2.2,p.1.1::p.1.2.2.1,none)
  else (p.2.2,p.1.1::p.1.2.2.1.filter (fun k => k < p.1.1),some p.1.1)

private theorem primrec_roundOutput : Primrec roundOutput := by
  have ht : Primrec (fun p : (ℕ × PriorityRoundState) × (ℕ × RawPairedCondition) => p.1.1) := Primrec.fst.comp .fst
  have hs : Primrec (fun p : (ℕ × PriorityRoundState) × (ℕ × RawPairedCondition) => p.1.2) := Primrec.snd.comp .fst
  have hl := Primrec.fst.comp (Primrec.snd.comp hs)
  have ho : Primrec (fun p : (ℕ × PriorityRoundState) × (ℕ × RawPairedCondition) => p.2.2) := Primrec.snd.comp .snd
  exact Primrec.ite ((Primrec.eq.comp (Primrec.option_isSome.comp (Primrec.snd.comp (Primrec.snd.comp hs))) (.const true))) hs
    (Primrec.ite (primrec_priorityMem.comp ht hl) hs
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 0))
        (ho.pair (hl.pair (.const none)))
        (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 1))
          (ho.pair ((Primrec.list_cons.comp ht hl).pair (.const none)))
          (ho.pair ((Primrec.list_cons.comp ht (primrec_priorityFilter.comp (ht.pair hl))).pair
            (Primrec.option_some.comp ht))))))

variable {O : Set (ℕ →. ℕ)} {service : PriorityService}

/-- A single program handles every priority and every round state. -/
theorem computableIn_priorityRoundStep (hs : ComputableIn₂ O service) :
    ComputableIn₂ O (priorityRoundStep service) := by
  have ha : Primrec (fun p : ℕ × PriorityRoundState => (p.1,withCommitment p.2.1 p.1)) :=
    Primrec.fst.pair (primrec_withCommitment.comp (Primrec.fst.comp .snd) .fst)
  have hout := computableIn_comp_general hs ha.computableIn
  have h := computableIn_comp_general primrec_roundOutput.computableIn
    (computableIn_pair_general Primrec.id.computableIn hout)
  exact h.of_eq fun p => by rfl

attribute [local irreducible] priorityRoundStep

/-- Recursion is uniform in the entire seed, encoded as the natural parameter. -/
theorem computableIn_priorityRound (hs : ComputableIn₂ O service) :
    ComputableIn₂ O (priorityRound service) := by
  change ComputableIn O (fun p : ℕ × PriorityRoundState => priorityRound service p.1 p.2)
  let read : ℕ → PriorityRoundState := fun n => (Encodable.decode n).getD default
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (.const _)
  have hg : ComputableIn₂ O
      (fun (_ : ℕ) (p : ℕ × PriorityRoundState) => priorityRoundStep service p.1 p.2) :=
    computableIn_comp_general
      (f := fun p : ℕ × PriorityRoundState => priorityRoundStep service p.1 p.2)
      (g := fun p : ℕ × (ℕ × PriorityRoundState) => p.2)
      (computableIn_priorityRoundStep (service := service) hs)
      (Primrec.snd : Primrec (fun p : ℕ × (ℕ × PriorityRoundState) => p.2)).computableIn
  have hrec := Forcing.computableIn_nat_rec (f := read)
    (g := fun (_ : ℕ) (p : ℕ × PriorityRoundState) => priorityRoundStep service p.1 p.2) hr.computableIn hg
  have ha : Primrec (fun p : ℕ × PriorityRoundState => (Encodable.encode p.2,p.1)) :=
    (Primrec.encode.comp .snd).pair .fst
  exact (computableIn_comp_general hrec ha.computableIn).of_eq fun p => by
    apply congrArg Part.some
    change Nat.rec (motive := fun _ => PriorityRoundState) ((Encodable.decode (Encodable.encode p.2)).getD default)
      (fun i b => priorityRoundStep service i b) p.1 = _
    rw [Encodable.encodek]
    rfl

attribute [local irreducible] priorityRound

theorem primrec_priorityPad : Primrec₂ priorityPad := by
  have hz : Primrec (fun n : ℕ => List.replicate (n+1) false) := by
    have h : Primrec (fun n : ℕ => (List.range (n+1)).map (fun _ => false)) := Primrec.list_map (Primrec.list_range.comp Primrec.succ)
      (Primrec.const false).to₂
    exact h.of_eq fun n => by simp
  exact (Primrec.list_append.comp (Primrec.fst.comp .snd) (hz.comp .fst)).pair
    ((Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) (hz.comp .fst)).pair
      (Primrec.succ.comp .fst))

theorem computableIn_priorityRoundFrom (hs : ComputableIn₂ O service) :
    ComputableIn₂ O (priorityRoundFrom service) := by
  have ha : Primrec (fun p : ℕ × PriorityState => (p.1+1,(p.2.1,p.2.2,(none : Option ℕ)))) :=
    (Primrec.succ.comp .fst).pair ((Primrec.fst.comp .snd).pair
      ((Primrec.snd.comp .snd).pair (.const none)))
  exact computableIn_comp_general
    (f := fun p : ℕ × PriorityRoundState => priorityRound service p.1 p.2)
    (g := fun p : ℕ × PriorityState => (p.1+1,(p.2.1,p.2.2,(none : Option ℕ))))
    (computableIn_priorityRound (service := service) hs) ha.computableIn

attribute [local irreducible] priorityRoundFrom priorityPad

theorem computableIn_priorityTrajectory (hs : ComputableIn₂ O service) :
    ComputableIn O (priorityTrajectory service) := by
  have ho : ComputableIn O (fun p : ℕ × PriorityState => priorityRoundFrom service p.1 p.2) := computableIn_priorityRoundFrom (service := service) hs
  have hpad := computableIn_comp_general primrec_priorityPad.computableIn
    (computableIn_pair_general Primrec.fst.computableIn
      (computableIn_comp_general Primrec.fst.computableIn ho))
  have hflags := computableIn_comp_general (Primrec.fst.comp Primrec.snd).computableIn ho
  have hstep := computableIn_pair_general hpad hflags
  have hg : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × PriorityState) =>
      (priorityPad p.1 (priorityRoundFrom service p.1 p.2).1,
        (priorityRoundFrom service p.1 p.2).2.1)) := computableIn_comp_general
    (f := fun p : ℕ × PriorityState =>
      (priorityPad p.1 (priorityRoundFrom service p.1 p.2).1,
        (priorityRoundFrom service p.1 p.2).2.1)) hstep
    (Primrec.snd : Primrec (fun p : ℕ × (ℕ × PriorityState) => p.2)).computableIn
  have hr := Forcing.computableIn_nat_rec
    (g := fun (_ : ℕ) (p : ℕ × PriorityState) =>
      (priorityPad p.1 (priorityRoundFrom service p.1 p.2).1,
        (priorityRoundFrom service p.1 p.2).2.1))
    (ComputableIn.const ((([],[],0),[]) : PriorityState)) hg
  change ComputableIn O (fun n => Nat.rec (motive := fun _ => PriorityState) ((([],[],0),[]) : PriorityState)
    (fun stage prev => (priorityPad stage (priorityRoundFrom service stage prev).1,
      (priorityRoundFrom service stage prev).2.1)) n)
  exact computableIn_comp_general (g := fun n : ℕ => (0,n)) hr
    (Primrec.pair (.const 0) .id).computableIn


end TuringJump.Coding
