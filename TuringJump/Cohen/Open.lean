module

public import TuringJump.Cohen.Generic

/-! # Relative enumerable open tests for the constructed generic complement

Compile the finite-prefix membership search into one fixed program. Its oracle
is the actual even/odd join; the base and the varying path are never used to
choose separate programs.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

open Encodable Forcing

namespace RelativeCode

theorem eval_left_at (g : ℕ →. ℕ) (n : ℕ) :
    eval g left n = Part.some n.unpair.1 := rfl

theorem eval_right_at (g : ℕ →. ℕ) (n : ℕ) :
    eval g right n = Part.some n.unpair.2 := rfl

theorem eval_comp_at (g : ℕ →. ℕ) (c d : RelativeCode) (n : ℕ) :
    eval g (comp c d) n = (eval g d n).bind (fun k => eval g c k) := rfl

theorem eval_pair_at (g : ℕ →. ℕ) (c d : RelativeCode) (n : ℕ) :
    eval g (pair c d) n = (eval g c n).bind
      (fun a => (eval g d n).map (Nat.pair a)) := by
  simp [eval, Seq.seq]

theorem eval_rfind_at (g : ℕ →. ℕ) (c : RelativeCode) (n : ℕ) :
    eval g (rfind c) n = Nat.rfind (fun k =>
      (eval g c (Nat.pair n k)).map (fun m => decide (m = 0))) := rfl

def booleanPrefixResult (code : ℕ) : ℕ :=
  encode (((decode (α := List ℕ) code).getD []).map (fun n => decide (n = 1)))

theorem primrec_booleanPrefixResult : Primrec booleanPrefixResult := by
  have hd : Primrec (fun code : ℕ => (decode (α := List ℕ) code).getD []) :=
    Primrec.option_getD.comp Primrec.decode (.const [])
  have hb : Primrec (fun p : ℕ × ℕ => decide (p.2 = 1)) :=
    (Primrec.eq.comp .snd (.const 1)).decide
  exact Primrec.encode.comp (Primrec.list_map hd hb.to₂)

noncomputable def rightPrefixCode : RelativeCode :=
  comp (ofPrimrec primrec_booleanPrefixResult) (subst rightOracleCode oraclePrefixCode)

theorem eval_rightPrefixCode (A H : Set ℕ) (k : ℕ) :
    eval (TuringJump.oracle (setJoin A H)) rightPrefixCode k =
      Part.some (encode (realPrefix (setReal H) k)) := by
  simp only [rightPrefixCode, eval, eval_rightSubst]
  have hp : eval (TuringJump.oracle H) oraclePrefixCode k =
      Part.some (encode (sequencePrefix (characteristic H) k)) :=
    eval_oraclePrefixCode (characteristic H) k
  rw [hp]
  simp only [Part.bind_eq_bind, Part.bind_some, eval_ofPrimrec]
  apply congrArg Part.some
  apply congrArg encode
  simp only [encodek, Option.getD_some, sequencePrefix, List.map_map]
  apply List.ext_getElem
  · simp [realPrefix]
  · intro i hi₁ hi₂
    simp [realPrefix, setReal]

/-- One bounded witness tests membership of a path prefix in the domain of c.
The witness pairs prefix length with an interpreter fuel/table bound. -/
noncomputable def openWitnessCode (c : RelativeCode) : RelativeCode :=
  comp (ofPrimrec primrec_optionSearchTest)
    (comp (subst leftOracleCode evalApproxCode)
      (pair (pair (const (encode c)) (comp rightPrefixCode left)) right))

theorem eval_openWitnessCode (A H : Set ℕ) (c : RelativeCode) (w : ℕ) :
    eval (TuringJump.oracle (setJoin A H)) (openWitnessCode c) w =
      Part.some (optionSearchTest (encode
        (evalApprox (characteristic A)
          (Nat.pair (encode c) (encode (realPrefix (setReal H) w.unpair.1))) w.unpair.2))) := by
  have ha (q : ℕ) : eval (TuringJump.oracle A) evalApproxCode q =
      Part.some (encode (evalApprox (characteristic A) q.unpair.1 q.unpair.2)) :=
    eval_evalApproxCode (characteristic A) q
  simp only [openWitnessCode, eval_comp_at, eval_pair_at, eval_leftSubst,
    eval_const, eval_left_at, eval_right_at, Part.bind_some, Part.map_some,
    eval_rightPrefixCode, ha, eval_ofPrimrec, Nat.unpair_pair]

noncomputable def openSearchCode (c : RelativeCode) : RelativeCode :=
  rfind (comp (openWitnessCode c) right)

theorem dom_openSearchCode (A H : Set ℕ) (c : RelativeCode) (input : ℕ) :
    (eval (TuringJump.oracle (setJoin A H)) (openSearchCode c) input).Dom ↔
      ∃ k, (eval (TuringJump.oracle A) c (encode (realPrefix (setReal H) k))).Dom := by
  have heval : eval (TuringJump.oracle (setJoin A H)) (openSearchCode c) input =
      Nat.rfind (fun w => Part.some (decide
        (optionSearchTest (encode (evalApprox (characteristic A)
          (Nat.pair (encode c) (encode (realPrefix (setReal H) w.unpair.1))) w.unpair.2)) = 0))) := by
    simp only [openSearchCode, eval_rfind_at, eval_comp_at, eval_right_at, Part.bind_some,
      Nat.unpair_pair, eval_openWitnessCode, Part.map_some]
  rw [heval, Nat.rfind_dom]
  simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true,
    eq_comm (a := true), decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw⟩
    have hs := (optionSearchTest_encode
      (evalApprox (characteristic A)
        (Nat.pair (encode c) (encode (realPrefix (setReal H) w.unpair.1))) w.unpair.2)).mp hw
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨w.unpair.1, ?_⟩
    have hy' := evalApprox_sound (characteristic A) (by
      simpa only [Option.mem_def] using hy)
    change (eval (fun n => Part.some (characteristic A n)) c
      (encode (realPrefix (setReal H) w.unpair.1))).Dom
    simpa only [Nat.unpair_pair, evalNat, ofNat_encode] using hy'.1
  · rintro ⟨k, hk⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hk
    have hy' : y ∈ evalNat (TuringJump.oracle A)
        (Nat.pair (encode c) (encode (realPrefix (setReal H) k))).unpair.1
        (Nat.pair (encode c) (encode (realPrefix (setReal H) k))).unpair.2 := by
      simpa only [Nat.unpair_pair, evalNat, ofNat_encode] using hy
    obtain ⟨fuel, hf⟩ := evalApprox_complete (characteristic A) hy'
    refine ⟨Nat.pair k fuel, ?_⟩
    simp only [Nat.unpair_pair]
    apply (optionSearchTest_encode _).mpr
    exact Option.isSome_iff_exists.mpr ⟨y, by simpa only [Option.mem_def] using hf⟩

end RelativeCode

/-- Usual relative 1-genericity, stated for all relatively enumerable sets of
codes of finite binary words. Malformed codes never stand for queried prefixes. -/
def CohenGeneric (A G : Set ℕ) : Prop :=
  ∀ W : Set ℕ, RelativeRE A W →
    (∃ k, encode (realPrefix (setReal G) k) ∈ W) ∨
      ∃ σ : List Bool, InitialSegment σ (setReal G) ∧
        ∀ τ : List Bool, σ <+: τ → encode τ ∉ W

/-- Cylinder halting decisions meet or avoid every actual relatively enumerable
finite-word family. The same compiled search works for every completion. -/
theorem FiniteHaltingGeneric.cohenGeneric {A G : Set ℕ}
    (hg : FiniteHaltingGeneric A G) : CohenGeneric A G := by
  intro W hW
  classical
  obtain ⟨f, hf, hW⟩ := hW
  obtain ⟨c, hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hf
  let e := encode (RelativeCode.openSearchCode c)
  have hquestion (H : Set ℕ) :
      e ∈ setJump (setJoin A H) ↔
        ∃ k, encode (realPrefix (setReal H) k) ∈ W := by
    rw [mem_setJump_iff]
    change (RelativeCode.eval (oracle (setJoin A H))
      (RelativeCode.ofNat (encode (RelativeCode.openSearchCode c))) e).Dom ↔ _
    rw [RelativeCode.ofNat_encode, RelativeCode.dom_openSearchCode]
    simp only [hc, ← hW]
  by_cases hhit : ∃ k, encode (realPrefix (setReal G) k) ∈ W
  · exact Or.inl hhit
  · obtain ⟨σ, hσ, hconstant⟩ := hg e
    refine Or.inr ⟨σ, hσ, ?_⟩
    intro τ hστ hτ
    let H := prefixSet τ
    have hτH : InitialSegment τ (setReal H) := prefixSet_initialSegment τ
    have hσH := InitialSegment.of_prefix hστ hτH
    have heq : realPrefix (setReal H) τ.length = τ := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simpa [realPrefix] using (hτH i hi₂).symm
    have hleft := (hquestion H).mpr ⟨τ.length, by rw [heq]; exact hτ⟩
    exact hhit ((hquestion G).mp ((hconstant H hσH).mp hleft))

theorem cohenGeneric_lowGenericComplement (A : Set ℕ) :
    CohenGeneric A (lowGenericComplement A) :=
  (finiteHaltingGeneric_lowGenericComplement A).cohenGeneric


end TuringJump
