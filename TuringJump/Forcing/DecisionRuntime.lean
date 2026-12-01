module

public import TuringJump.Forcing.DecidingExtension
public import TuringJump.Forcing.CodedCounterSearch

/-! # The actual partial deciding-stage runtime -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.DecisionRuntime

open Encodable

abbrev Input := (Nat × List Nat) × Nat
abbrev Result := (Nat × List Nat) × Bool

def positiveAddress (p : Input) : Nat :=
  Nat.pair (encode (p.1.1,p.2,p.1.2.length + 1)) (encode ([] : List (List Bool)))

private theorem primrec_positiveAddress : Primrec positiveAddress :=
  Primrec₂.natPair.comp
    (Primrec.encode.comp ((Primrec.fst.comp .fst).pair
      (Primrec.snd.pair (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp .fst))))))
    (.const (encode ([] : List (List Bool))))

noncomputable def positiveTest (body : Nat × (Nat × Nat) → FiniteOracleTest) (p : Input) : Bool :=
  decide (characteristic (PiTwoTree.upperInf body) (positiveAddress p) = 1)

theorem positiveTest_eq_true_iff (body : Nat × (Nat × Nat) → FiniteOracleTest) (p : Input) :
    positiveTest body p = true ↔
      InfAbove (testedListTree (α := List Bool) (PiTwoTree.reject body)
        (encode (p.1.1,p.2,p.1.2.length+1))) [] := by
  simp only [positiveTest,decide_eq_true_eq,characteristic_eq_one_iff,
    positiveAddress,PiTwoTree.upperInf,Set.mem_ofPred_eq,Nat.unpair_pair,decodeList_encode]

theorem computableIn_positiveTest (A B : Set Nat)
    {body : Nat × (Nat × Nat) → FiniteOracleTest} (hb : ComputableIn {oracle B} body) :
    ComputableIn {oracle (setJoin A (setJump (setJump B)))} (positiveTest body) := by
  have hred := SetReducible.trans (PiTwoTree.upperInf_reducible_doubleJump_of_computableIn hb)
    (setReducible_setJoin_right A (setJump (setJump B)))
  have h := computableIn_comp_general (f := characteristic (PiTwoTree.upperInf body))
    (g := positiveAddress) hred primrec_positiveAddress.computableIn
  have ht := computableIn_comp_general (f := fun n : Nat => decide (n=1))
    (Primrec.eq.comp Primrec.id (.const 1)).decide.computableIn h
  exact ht.of_eq (fun _ => rfl)

def positiveArg (p : Input) : Nat := encode (p.1.1,p.2,p.1.2.length+1)

private theorem primrec_positiveArg : Primrec positiveArg :=
  Primrec.encode.comp ((Primrec.fst.comp .fst).pair
    (Primrec.snd.pair (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp .fst)))))

def positiveResult (p : Input × List Nat) : Nat := encode ((p.1.1.1,p.1.1.2 ++ p.2),false)

private theorem primrec_positiveResult : Primrec positiveResult :=
  Primrec.encode.comp
    (((Primrec.fst.comp (Primrec.fst.comp .fst)).pair
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp .fst)) .snd)).pair (.const false))

noncomputable def positive (pos : Nat →. List Nat) (p : Input) : Part Nat :=
  (pos (positiveArg p)).map (fun new => positiveResult (p,new))

theorem recursiveIn_positive {O : Set (Nat →. Nat)} {pos : Nat →. List Nat}
    (hp : RecursiveIn O pos) : RecursiveIn O (positive pos) := by
  have hpos := recursiveIn_comp (f := pos) (g := positiveArg) hp primrec_positiveArg.computableIn
  have h := recursiveIn_map (g := fun p new => positiveResult (p,new)) hpos primrec_positiveResult.computableIn
  exact h.of_eq (fun _ => rfl)

def negativeArg (p : Input × Nat) : Nat :=
  encode (p.2.unpair.1,Nat.pair p.1.2 p.2.unpair.2.unpair.1,p.2.unpair.2.unpair.2)

private theorem primrec_negativeArg : Primrec negativeArg := by
  have hu : Primrec (fun p : Input × Nat => p.2.unpair) := Primrec.unpair.comp .snd
  have hv := Primrec.unpair.comp (Primrec.snd.comp hu)
  exact Primrec.encode.comp ((Primrec.fst.comp hu).pair
    ((Primrec₂.natPair.comp (Primrec.snd.comp .fst) (Primrec.fst.comp hv)).pair (Primrec.snd.comp hv)))

def negativeResult (p : (Input × Nat) × List Nat) : Nat :=
  encode ((p.1.2.unpair.1,p.1.1.1.2 ++ p.2),true)

private theorem primrec_negativeResult : Primrec negativeResult :=
  Primrec.encode.comp
    (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp .fst))).pair
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp .fst))) .snd)).pair (.const true))

noncomputable def negative (A B : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (neg : Nat →. List Nat) (p : Input) : Part Nat :=
  (CodedCounterSearch.search A B body p).bind fun witness =>
    (neg (negativeArg (p,witness))).map (fun new => negativeResult ((p,witness),new))

theorem recursiveIn_negative (A B : Set Nat)
    {body : Nat × (Nat × Nat) → FiniteOracleTest} (hb : ComputableIn {oracle B} body)
    {neg : Nat →. List Nat}
    (hn : RecursiveIn {oracle (setJoin A (setJump (setJump B)))} neg) :
    RecursiveIn {oracle (setJoin A (setJump (setJump B)))} (negative A B body neg) := by
  have hneg := recursiveIn_comp (f := neg) (g := negativeArg) hn primrec_negativeArg.computableIn
  have hm := recursiveIn_map (g := fun p new => negativeResult (p,new))
    hneg primrec_negativeResult.computableIn
  have h := recursiveIn_bind (g := fun p witness =>
    (neg (negativeArg (p,witness))).map (fun new => negativeResult ((p,witness),new)))
    (CodedCounterSearch.recursiveIn_search A B hb) hm
  exact h.of_eq (fun _ => rfl)

noncomputable def decide (A B : Set Nat) (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (pos neg : Nat →. List Nat) (p : Input) : Part Nat :=
  if positiveTest body p then positive pos p else negative A B body neg p

theorem recursiveIn_decide (A B : Set Nat)
    {body : Nat × (Nat × Nat) → FiniteOracleTest} (hb : ComputableIn {oracle B} body)
    {pos neg : Nat →. List Nat}
    (hp : RecursiveIn {oracle (setJoin A (setJump (setJump B)))} pos)
    (hn : RecursiveIn {oracle (setJoin A (setJump (setJump B)))} neg) :
    RecursiveIn {oracle (setJoin A (setJump (setJump B)))} (decide A B body pos neg) :=
  recursiveIn_cond_nat (computableIn_positiveTest A B hb)
    (recursiveIn_positive hp) (recursiveIn_negative A B hb hn)

/-- One actual program realizes the deciding-extension construction on every
valid stored state. Invalid states are allowed to diverge. -/
theorem exists_deciding_program (A B : Set Nat)
    (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (hb : ComputableIn {oracle B} body) (hnot : ¬ SetReducible A (setJump B)) :
    ∃ step : Input →. Nat,
      RecursiveIn {oracle (setJoin A (setJump (setJump B)))} step ∧
      ∀ f codes z, CodedStateValid A (setJump (setJump B)) (f,codes) →
        ∃ g nextCodes bit,
          encode (((g,nextCodes),bit) : Result) ∈ step ((f,codes),z) ∧
          CodedStateValid A (setJump (setJump B)) (g,nextCodes) ∧
          codedCondition (setJump (setJump B)) (g,nextCodes) ≤
            codedCondition (setJump (setJump B)) (f,codes) ∧
          (∀ a ∈ (FiniteFunctional.functionalOfNat g).axioms,
            InitialSegment a.use (characteristicReal A) →
              a ∈ (FiniteFunctional.functionalOfNat f).axioms) ∧
          ((bit = false ∧ ForcesPiTwo (codedCondition (setJump (setJump B)) (g,nextCodes))
              (fun m n => (body (z,(m,n))).asFormula)) ∨
            (bit = true ∧ ∃ m, ForcesPiOne (codedCondition (setJump (setJump B)) (g,nextCodes))
              (fun n => .neg (body (z,(m,n))).asFormula))) := by
  classical
  obtain ⟨pos,hpos,hposSpec⟩ := exists_piTwo_protection_selector A B body hb hnot
  obtain ⟨neg,hneg,hnegSpec⟩ := exists_piOne_protection_selector A B
    (PiTwoTree.counterBody body) (PiTwoTree.computableIn_counterBody hb) hnot
  refine ⟨decide A B body pos neg,recursiveIn_decide A B hb hpos hneg,?_⟩
  intro f codes z hv
  let D := setJump (setJump B)
  let L := codes.map (programReal D)
  by_cases hp : positiveTest body ((f,codes),z) = true
  · have ht := (positiveTest_eq_true_iff body ((f,codes),z)).mp hp
    have hex := (PiTwoTree.infAbove_nil_iff body f z (codes.length+1)).mp ht
    obtain ⟨new,hnew,_,hnt,hna,hforce⟩ := hposSpec f z (codes.length+1) hex
    refine ⟨f,codes ++ new,false,?_,⟨programsTotal_append hv.1 hnt,?_⟩,?_,?_,Or.inl ⟨rfl,?_⟩⟩
    · rw [decide,ite_eq_left hp,positive]
      exact Part.mem_map (fun new => positiveResult (((f,codes),z),new)) hnew
    · simpa only [List.map_append,List.mem_append,not_or] using And.intro hv.2 hna
    · simpa only [codedCondition,Condition.protect,List.map_append,D] using
        Condition.protect_le (codedCondition D (f,codes)) (new.map (programReal D))
    · intro a ha _
      exact ha
    · apply hforce.mono
      apply Condition.same_functional_le
      · rfl
      · intro X hX
        simpa only [codedCondition,List.map_append] using List.mem_append_right L hX
  · have hn : ¬ InfAbove (testedListTree (α := List Bool) (PiTwoTree.reject body)
        (encode (f,z,codes.length+1))) [] := fun ht => hp ((positiveTest_eq_true_iff _ _).mpr ht)
    obtain ⟨w,hw⟩ := Part.dom_iff_mem.mp (CodedCounterSearch.search_dom A B body f codes z hv.1 hn)
    obtain ⟨he,hi⟩ := CodedCounterSearch.search_spec A B body f codes z w hv.1 hw
    let g := w.unpair.1
    let m := w.unpair.2.unpair.1
    let k := w.unpair.2.unpair.2
    have hi' : Nat.pair (encode (g,Nat.pair z m,k)) (encode ([] : List (List Bool))) ∈
        PiTwoTree.lowerInf body := hi
    have hex := (PiTwoTree.mem_lowerInf_iff body g z m k).mp hi'
    have hex' : ∃ K : List Real, K.length = k ∧
        ForcesPiOne ⟨FiniteFunctional.functionalOfNat g,K⟩
          (fun n => (PiTwoTree.counterBody body (Nat.pair z m,n)).asFormula) := by
      obtain ⟨K,hlen,hf⟩ := hex
      exact ⟨K,hlen,(PiTwoTree.forces_counterBody_iff body _ z m).mpr hf⟩
    obtain ⟨new,hnew,_,hnt,hna,hforce⟩ := hnegSpec g (Nat.pair z m) k hex'
    refine ⟨g,codes ++ new,true,?_,⟨programsTotal_append hv.1 hnt,?_⟩,?_,?_,Or.inr ⟨rfl,m,?_⟩⟩
    · rw [decide,ite_eq_right hp,negative]
      apply Part.mem_bind hw
      exact Part.mem_map (fun new => negativeResult ((((f,codes),z),w),new)) hnew
    · simpa only [List.map_append,List.mem_append,not_or] using And.intro hv.2 hna
    · refine ⟨he.inclusion,he.longer,?_,?_⟩
      · intro X hX
        simpa only [codedCondition,List.map_append] using
          List.mem_append_left (new.map (programReal D)) hX
      · intro a ha hna X hX
        exact he.avoids a ha hna X (List.mem_append_left _ hX)
    · intro a ha huse
      exact Condition.applicable_mem he (by simp) ha huse
    · apply ((PiTwoTree.forces_counterBody_iff body _ z m).mp hforce).mono
      apply Condition.same_functional_le
      · rfl
      · intro X hX
        simpa only [codedCondition,List.map_append] using List.mem_append_right L hX

end TuringJump.Forcing.DecisionRuntime
