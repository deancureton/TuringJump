module

public import TuringJump.Cohen.Insertion.AdaptiveResidual

/-! One actual relative computation of the adaptive finite codec for an
arbitrary original fixed oracle. The finite transition runtime is related to
the existing codec by exact accumulator invariants. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.CohenInsertion.AdaptiveResidual
open Encodable

/-- Relative iteration of one actual encoded-state transition. -/
theorem computableIn_state_iterate {β : Type*} [Primcodable β] [Inhabited β]
    {O : Set (ℕ →. ℕ)} {g : β → β} (hg : ComputableIn O g) :
    ComputableIn O (fun p : β × ℕ => g^[p.2] p.1) := by
  let read : ℕ → β := fun n => (Encodable.decode n).getD default
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have hs : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × β) => g p.2) :=
    computableIn_comp_general hg (Primrec.snd.comp Primrec.snd).computableIn
  have hrec := Forcing.computableIn_nat_rec hr.computableIn hs
  have hi : Primrec (fun p : β × ℕ => (Encodable.encode p.1,p.2)) :=
    (Primrec.encode.comp Primrec.fst).pair Primrec.snd
  have h := computableIn_comp_general hrec hi.computableIn
  apply h.of_eq
  intro p
  simp only [read,Encodable.encodek,Option.getD_some]
  congr 1
  induction p.2 with
  | zero => rfl
  | succ n ih => simp only [ih,Function.iterate_succ_apply']

abbrev EncodeState := ℕ × List Bool × List Bool × List Bool × List Bool

/-- One bounded-data transition supplied with its one actual oracle bit. -/
def encodeStepWithBit (x : EncodeState × Bool) : EncodeState :=
  let s := x.1
  if s.2.1 = [] then s
  else if s.2.1.headI then
    (s.1+1,s.2.1.tail,s.2.2.1,x.2::s.2.2.2.1,true::s.2.2.2.2)
  else if s.2.2.1 = [] then
    (s.1,s.2.1.tail,[],s.2.2.2.1,s.2.2.2.2)
  else
    (s.1,s.2.1.tail,s.2.2.1.tail,s.2.2.1.headI::s.2.2.2.1,
      if s.2.2.1.headI = x.2 then false::s.2.2.2.2 else s.2.2.2.2)

theorem primrec_encodeStepWithBit : Primrec encodeStepWithBit := by
  have hk : Primrec (fun x : EncodeState × Bool => x.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun x : EncodeState × Bool => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hf : Primrec (fun x : EncodeState × Bool => x.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hw : Primrec (fun x : EncodeState × Bool => x.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hr : Primrec (fun x : EncodeState × Bool => x.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hy : Primrec (fun x : EncodeState × Bool => x.2) := Primrec.snd
  have hmt := Primrec.list_tail.comp hm
  have hft := Primrec.list_tail.comp hf
  have hfh := Primrec.list_headI.comp hf
  have hOne := (Primrec.succ.comp hk).pair (hmt.pair (hf.pair
    ((Primrec.list_cons.comp hy hw).pair (Primrec.list_cons.comp (Primrec.const true) hr))))
  have hSkip := hk.pair (hmt.pair ((Primrec.const ([] : List Bool)).pair (hw.pair hr)))
  have hResidual := Primrec.ite (Primrec.eq.comp hfh hy)
    (Primrec.list_cons.comp (Primrec.const false) hr) hr
  have hZero := hk.pair (hmt.pair (hft.pair ((Primrec.list_cons.comp hfh hw).pair hResidual)))
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const [])) Primrec.fst
    (Primrec.ite (Primrec.eq.comp (Primrec.list_headI.comp hm) (Primrec.const true)) hOne
      (Primrec.ite (Primrec.eq.comp hf (Primrec.const [])) hSkip hZero))

/-- Source rank, unconsumed words and reversed accumulators. -/
def encodeStep (Y : ℕ → Bool) (s : EncodeState) : EncodeState :=
  encodeStepWithBit (s,Y s.1)

/-- The actual transition needs one oracle query, with primitive bookkeeping. -/
theorem computableIn_encodeStep {O : Set (ℕ →. ℕ)} {Y : ℕ → Bool}
    (hY : ComputableIn O Y) : ComputableIn O (encodeStep Y) := by
  have hb : ComputableIn O (fun s : EncodeState => Y s.1) :=
    computableIn_comp_general hY Primrec.fst.computableIn
  have hp : ComputableIn O (fun s : EncodeState => (s,Y s.1)) :=
    computableIn_pair_general Primrec.id.computableIn hb
  change ComputableIn O (fun s : EncodeState => encodeStepWithBit (s,Y s.1))
  exact computableIn_comp_general primrec_encodeStepWithBit.computableIn hp

/-- Runtime outputs agree exactly with the original recursive codec, including
its total defaults on malformed finite inputs. -/
theorem encodeStep_iterate_output (Y : ℕ → Bool) (m f w r : List Bool) (k : ℕ) :
    let s := (encodeStep Y)^[m.length] (k,m,f,w,r)
    (s.2.2.2.1,s.2.2.2.2) =
      ((encode Y k m f).1.reverse ++ w,(encode Y k m f).2.reverse ++ r) := by
  induction m generalizing f w r k with
  | nil => simp [encode]
  | cons b m ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    cases b with
    | true =>
      simp only [encodeStep,encodeStepWithBit,List.cons_ne_nil,ite_false,List.headI_cons,
        ite_true,List.tail_cons]
      rw [ih]
      simp [encode,List.reverse_cons,List.append_assoc]
    | false =>
      cases f with
      | nil =>
        simp only [encodeStep,encodeStepWithBit,List.cons_ne_nil,ite_false,List.headI_cons,
          Bool.false_eq_true,ite_true,List.tail_cons]
        exact ih [] w r k
      | cons a f =>
        by_cases ha : a = Y k
        · simp only [encodeStep,encodeStepWithBit,List.cons_ne_nil,ite_false,List.headI_cons,
            Bool.false_eq_true,List.tail_cons,ha,ite_true]
          rw [ih]
          simp [encode,List.reverse_cons,List.append_assoc]
        · simp only [encodeStep,encodeStepWithBit,List.cons_ne_nil,ite_false,List.headI_cons,
            Bool.false_eq_true,List.tail_cons,ha]
          rw [ih]
          simp [encode,ha,List.reverse_cons,List.append_assoc]

/-- One relative computation of the entire finite encoder, uniformly in the initial source rank
and both finite words. No legality restriction is needed. -/
theorem computableIn_encode {O : Set (ℕ →. ℕ)} {Y : ℕ → Bool}
    (hY : ComputableIn O Y) :
    ComputableIn O (fun p : ℕ × List Bool × List Bool => encode Y p.1 p.2.1 p.2.2) := by
  have hi : Primrec (fun p : ℕ × List Bool × List Bool =>
      ((p.1,p.2.1,p.2.2,([] : List Bool),([] : List Bool)),p.2.1.length)) :=
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair ((Primrec.const []).pair (Primrec.const []))))).pair
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
  have ho : Primrec (fun s : EncodeState => (s.2.2.2.1.reverse,s.2.2.2.2.reverse)) :=
    (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair
      (Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hRun := computableIn_comp_general
    (computableIn_state_iterate (computableIn_encodeStep hY)) hi.computableIn
  have h := computableIn_comp_general ho.computableIn hRun
  apply h.of_eq
  intro p
  simp only [Part.some_inj]
  have he := encodeStep_iterate_output Y p.2.1 p.2.2 [] [] p.1
  simp only [List.append_nil] at he
  apply Prod.ext
  · simpa only [List.reverse_reverse] using congrArg (fun q => q.1.reverse) he
  · simpa only [List.reverse_reverse] using congrArg (fun q => q.2.reverse) he


/-- Literal numerical coding of the two finite words. -/
def wordPairCode (p : List Bool × List Bool) : ℕ :=
  Nat.pair (Encodable.encode p.1) (Encodable.encode p.2)

/-- Total reader with explicit defaults; a round-trip guard rejects junk. -/
def readWordPair (n : ℕ) : List Bool × List Bool :=
  ((Encodable.decode (α := List Bool) n.unpair.1).getD [],
    (Encodable.decode (α := List Bool) n.unpair.2).getD [])

theorem primrec_wordPairCode : Primrec wordPairCode :=
  Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)

theorem primrec_readWordPair : Primrec readWordPair :=
  (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.const [])).pair
  (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
    (Primrec.const []))

@[simp] theorem readWordPair_wordPairCode (p : List Bool × List Bool) :
    readWordPair (wordPairCode p) = p := by
  simp only [readWordPair,wordPairCode,Nat.unpair_pair,Encodable.encodek,Option.getD_some,Prod.mk.eta]

theorem wordPairCode_injective : Function.Injective wordPairCode := by
  intro p q h
  simpa only [readWordPair_wordPairCode] using congrArg readWordPair h

/-- Zero-mask counting is primitive recursive on the actual finite lists. -/
theorem primrec_zeros : Primrec zeros := by
  have h := Primrec.list_length.comp
    (Primrec.listFilter (Primrec.eq.comp (Primrec.id (α := Bool)) (Primrec.const false)))
  apply h.of_eq
  intro m
  induction m with
  | nil => rfl
  | cons b m ih =>
    have ih' : (m.filter (fun b => !b)).length = zeros m := by simpa using ih
    cases b <;> simp [zeros,ih']

/-- Validity is an actual primitive-recursive predicate on natural numbers. -/
def ValidSourceCode (n : ℕ) : Prop :=
  wordPairCode (readWordPair n) = n ∧ Legal (readWordPair n).1 (readWordPair n).2



end TuringJump.CohenInsertion.AdaptiveResidual
