module

public import TuringJump.Forcing.FiniteOracleTest
public import TuringJump.Computability.Oracle.Finite

/-! # A fixed finite-Boolean Pi-two double-jump normal form

The compiler enumerates all binary tables of the requested size and retains
exactly those on which an ordinary bounded computation returns the requested
answer. Its syntax and generator do not depend on an oracle.

Outer certificates give a proposed jump prefix, bounded outer computation, and
a guarded vector of positive inner witnesses. A universal challenge tests every
negative position. Complementing this actual Sigma-two matrix gives the fixed
primitive recursive Pi-two presentation of double-jump nonmembership.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing
namespace DoubleJumpNormalForm

open RelativeCode



/-- Ordinary finite-table computation, with no oracle parameter. -/
noncomputable def tableRun (w : List Bool) (p fuel : ℕ) : Option ℕ :=
  Nat.Partrec.Code.evaln fuel
    (compile (tableCode (w.map Bool.toNat)) (ofNat p.unpair.1)) p.unpair.2

/-- A finite accepted-prefix table for one approximation certificate. -/
noncomputable def approximationTest (p s y : ℕ) : FiniteOracleTest :=
  (s.unpair.1, (words [false, true] s.unpair.1).filter
    (fun w => decide (tableRun w p s.unpair.2 = some y)))

theorem tableRun_prefixBits (v : ℕ → Bool) (p s : ℕ) :
    tableRun (sequencePrefix v s.unpair.1) p s.unpair.2 =
      evalApprox (fun n => Bool.toNat (v n)) p s := by
  simp [tableRun, evalApprox, sequencePrefix, sequencePrefix, List.map_map,
    Function.comp_def]

/-- Exact adequacy, including negative oracle answers. -/
theorem eval_approximationTest (v : ℕ → Bool) (p s y : ℕ) :
    FiniteOracleTest.eval v (approximationTest p s y) = true ↔
      evalApprox (fun n => Bool.toNat (v n)) p s = some y := by
  simp [FiniteOracleTest.eval, FiniteOracleTest.evalBits, approximationTest,
    tableRun_prefixBits]

/-- The ordinary table evaluator is primitive recursive in all finite inputs. -/
private theorem primrec_tableRun :
    Primrec (fun q : List Bool × (ℕ × ℕ) => tableRun q.1 q.2.1 q.2.2) := by
  have ht : Primrec (fun w : List Bool => w.map Bool.toNat) :=
    Primrec.list_map Primrec.id ((Primrec.dom_bool Bool.toNat).comp Primrec.snd).to₂
  have hp : Primrec (fun q : List Bool × (ℕ × ℕ) => q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hf : Primrec (fun q : List Bool × (ℕ × ℕ) => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have he := (Primrec.fst.comp Primrec.unpair).comp hp
  have hn := (Primrec.snd.comp Primrec.unpair).comp hp
  exact Nat.Partrec.Code.primrec_evaln.comp
    ((hf.pair (primrec_compile_ofNat.comp
      (primrec_tableCode.comp (ht.comp Primrec.fst)) he)).pair hn)

/-- The accepted-prefix compiler is an actual primitive recursive generator. -/
private theorem primrec_approximationTest :
    Primrec (fun q : ℕ × (ℕ × ℕ) => approximationTest q.1 q.2.1 q.2.2) := by
  have hs : Primrec (fun q : ℕ × (ℕ × ℕ) => q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hb := (Primrec.fst.comp Primrec.unpair).comp hs
  have hf := (Primrec.snd.comp Primrec.unpair).comp hs
  have hargs : Primrec (fun q : List Bool × (ℕ × (ℕ × ℕ)) =>
      (q.1, (q.2.1, q.2.2.1.unpair.2))) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (hf.comp Primrec.snd))
  have hR : PrimrecRel (fun (w : List Bool) (q : ℕ × (ℕ × ℕ)) =>
      tableRun w q.1 q.2.1.unpair.2 = some q.2.2) :=
    Primrec.eq.comp (primrec_tableRun.comp hargs)
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact hb.pair (hR.listFilter.comp ((primrec_words [false, true]).comp hb) Primrec.id)

/-- Constant tests use the unique empty prefix. -/
def constantTest (b : Bool) : FiniteOracleTest := (0, bif b then [[]] else [])

@[simp] theorem eval_constantTest (v : ℕ → Bool) (b : Bool) :
    FiniteOracleTest.eval v (constantTest b) = b := by
  cases b <;> simp [constantTest, FiniteOracleTest.eval, FiniteOracleTest.evalBits,
    sequencePrefix]

/-- Finite conjunction is constructed from actual finite test data. -/
def allTests (ts : List FiniteOracleTest) : FiniteOracleTest :=
  ts.foldr FiniteOracleTest.conj (constantTest true)

@[simp] theorem eval_allTests (v : ℕ → Bool) (ts : List FiniteOracleTest) :
    FiniteOracleTest.eval v (allTests ts) = true ↔
      ∀ t ∈ ts, FiniteOracleTest.eval v t = true := by
  induction ts with
  | nil => simp [allTests]
  | cons t ts ih => simpa only [allTests, List.foldr_cons, FiniteOracleTest.eval_conj,
      Bool.and_eq_true, List.mem_cons, forall_eq_or_imp] using (and_congr_right (fun _ => ih))

/-- A proposed jump prefix, outer fuel, and one positive witness per position.
All fields are finite data, with no semantic correctness properties. -/
abbrev Certificate := List Bool × (ℕ × List (ℕ × ℕ))

/-- A global negative challenge contains an approximation size/fuel and output. -/
noncomputable def positionTest (u : Certificate) (v i : ℕ) : FiniteOracleTest :=
  if u.1.getD i false then
    approximationTest (Nat.pair i i) (u.2.2.getD i (0, 0)).1
      (u.2.2.getD i (0, 0)).2
  else FiniteOracleTest.neg (approximationTest (Nat.pair i i) v.unpair.1 v.unpair.2)

/-- The actual Sigma-two finite matrix, including a witness-list length guard. -/
noncomputable def sigmaTest (e : ℕ) (u : Certificate) (v : ℕ) : FiniteOracleTest :=
  FiniteOracleTest.conj
    (constantTest (decide (u.2.2.length = u.1.length) &&
      (tableRun u.1 (Nat.pair e e) u.2.1).isSome))
    (allTests ((List.range u.1.length).map (positionTest u v)))

/-- Single jump membership has exactly the finite certificates tested above. -/
theorem mem_jump_iff_approximation (A : Set ℕ) (i : ℕ) :
    i ∈ setJump A ↔ ∃ s y,
      FiniteOracleTest.eval (setReal A) (approximationTest (Nat.pair i i) s y) = true := by
  simp only [eval_approximationTest, Bool.toNat, setReal_toNat]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp h
    change y ∈ evalNat (fun n => Part.some (characteristic A n)) i i at hy
    obtain ⟨s, hs⟩ := evalApprox_complete (characteristic A)
      (p := Nat.pair i i) (by simpa only [Nat.unpair_pair] using hy)
    exact ⟨s, y, hs⟩
  · rintro ⟨s, y, hy⟩
    have h := evalApprox_sound (characteristic A) (p := Nat.pair i i) (s := s)
      (y := y) hy
    apply Part.dom_iff_mem.mpr
    refine ⟨y, ?_⟩
    change y ∈ evalNat (fun n => Part.some (characteristic A n)) i i
    simpa only [Nat.unpair_pair] using h

theorem eval_sigmaTest (a : ℕ → Bool) (e : ℕ) (u : Certificate) (v : ℕ) :
    FiniteOracleTest.eval a (sigmaTest e u v) = true ↔
      u.2.2.length = u.1.length ∧
      (tableRun u.1 (Nat.pair e e) u.2.1).isSome = true ∧
      ∀ i < u.1.length, FiniteOracleTest.eval a (positionTest u v i) = true := by
  simp [sigmaTest, and_assoc]

/-- Universal negative challenges force every proposed jump answer to be exact. -/
theorem certificate_prefix (A : Set ℕ) (e : ℕ) (u : Certificate)
    (h : ∀ v, FiniteOracleTest.eval (setReal A) (sigmaTest e u v) = true) :
    u.1 = sequencePrefix (setReal (setJump A)) u.1.length := by
  classical
  have hi : ∀ i < u.1.length, u.1.getD i false = setReal (setJump A) i := by
    intro i hi
    have hpos := (eval_sigmaTest _ _ _ 0).mp (h 0)
    cases hb : u.1.getD i false with
    | true =>
      have hp := hpos.2.2 i hi
      simp only [positionTest, hb, ↓reduceIte] at hp
      have hm := (mem_jump_iff_approximation A i).mpr
        ⟨(u.2.2.getD i (0, 0)).1, (u.2.2.getD i (0, 0)).2, hp⟩
      simp [setReal, hm]
    | false =>
      have hm : i ∉ setJump A := by
        intro hm
        obtain ⟨s, y, hy⟩ := (mem_jump_iff_approximation A i).mp hm
        have hn := ((eval_sigmaTest _ _ _ (Nat.pair s y)).mp (h (Nat.pair s y))).2.2 i hi
        simp only [positionTest, hb, Bool.false_eq_true, ↓reduceIte,
          FiniteOracleTest.eval_neg, Nat.unpair_pair, hy, Bool.not_true, Bool.false_eq_true] at hn
      simp [setReal, hm]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have he := hi i hi₁
    simpa only [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] using
      he.trans (sequencePrefix_getD _ _ _ false hi₁).symm

/-- Every accepted outer certificate is genuine double-jump halting. -/
theorem sigmaTest_sound (A : Set ℕ) (e : ℕ) (u : Certificate)
    (h : ∀ v, FiniteOracleTest.eval (setReal A) (sigmaTest e u v) = true) :
    e ∈ setJump (setJump A) := by
  have ht := certificate_prefix A e u h
  have hr := ((eval_sigmaTest _ _ _ 0).mp (h 0)).2.1
  rw [ht] at hr
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hr
  apply (mem_jump_iff_approximation (setJump A) e).mpr
  refine ⟨Nat.pair u.1.length u.2.1, y, ?_⟩
  rw [eval_approximationTest]
  simpa only [tableRun, evalApprox, sequencePrefix, sequencePrefix,
    Nat.unpair_pair, List.map_map, Function.comp_def] using hy

private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) (n i : ℕ)
    (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- Finite positive witness vectors exist without assuming any presentation. -/
theorem positive_witnesses (A : Set ℕ) (n : ℕ) :
    ∃ ws : List (ℕ × ℕ), ws.length = n ∧ ∀ i < n, i ∈ setJump A →
      FiniteOracleTest.eval (setReal A)
        (approximationTest (Nat.pair i i) (ws.getD i (0, 0)).1
          (ws.getD i (0, 0)).2) = true := by
  classical
  have hw : ∀ i, ∃ w : ℕ × ℕ, i ∈ setJump A →
      FiniteOracleTest.eval (setReal A) (approximationTest (Nat.pair i i) w.1 w.2) = true := by
    intro i
    by_cases hi : i ∈ setJump A
    · obtain ⟨s, y, hy⟩ := (mem_jump_iff_approximation A i).mp hi
      exact ⟨(s, y), fun _ => hy⟩
    · exact ⟨(0, 0), fun h => (hi h).elim⟩
  choose w hw using hw
  refine ⟨(List.range n).map w, by simp, ?_⟩
  intro i hi hm
  simpa only [getD_map_range w (0, 0) n i hi] using hw i hm

/-- Every actual double-jump computation supplies an accepted finite certificate. -/
theorem sigmaTest_complete (A : Set ℕ) (e : ℕ) (h : e ∈ setJump (setJump A)) :
    ∃ u : Certificate, ∀ v, FiniteOracleTest.eval (setReal A) (sigmaTest e u v) = true := by
  classical
  obtain ⟨s, y, hy⟩ := (mem_jump_iff_approximation (setJump A) e).mp h
  let tau := sequencePrefix (setReal (setJump A)) s.unpair.1
  obtain ⟨ws, hlen, hw⟩ := positive_witnesses A s.unpair.1
  refine ⟨(tau, s.unpair.2, ws), ?_⟩
  intro v
  rw [eval_sigmaTest]
  refine ⟨by simpa [tau] using hlen, ?_, ?_⟩
  · have hr : tableRun tau (Nat.pair e e) s.unpair.2 = some y := by
      rw [eval_approximationTest] at hy
      simpa only [tau, tableRun_prefixBits] using hy
    simp only [hr, Option.isSome_some]
  · intro i hi
    have hi' : i < s.unpair.1 := by simpa [tau] using hi
    have hb : tau.getD i false = setReal (setJump A) i :=
      sequencePrefix_getD _ _ _ false hi'
    by_cases hm : i ∈ setJump A
    · have ht : tau.getD i false = true := by simpa [setReal, hm] using hb
      simp only [positionTest, ht, ↓reduceIte]
      exact hw i hi' hm
    · have ht : tau.getD i false = false := by simpa [setReal, hm] using hb
      simp only [positionTest, ht, Bool.false_eq_true, ↓reduceIte, FiniteOracleTest.eval_neg,
        Bool.not_eq_true']
      by_contra hn
      have hh : FiniteOracleTest.eval (setReal A)
          (approximationTest (Nat.pair i i) v.unpair.1 v.unpair.2) = true := by
        cases hx : FiniteOracleTest.eval (setReal A)
          (approximationTest (Nat.pair i i) v.unpair.1 v.unpair.2) <;> simp_all
      exact hm ((mem_jump_iff_approximation A i).mpr ⟨v.unpair.1, v.unpair.2, hh⟩)

/-- Exact Sigma-two presentation using actual finite tests and finite data. -/
theorem mem_doubleJump_iff (A : Set ℕ) (e : ℕ) :
    e ∈ setJump (setJump A) ↔
      ∃ u : Certificate, ∀ v, FiniteOracleTest.eval (setReal A) (sigmaTest e u v) = true :=
  ⟨sigmaTest_complete A e, fun ⟨u, hu⟩ => sigmaTest_sound A e u hu⟩

private theorem primrec_constantTest : Primrec constantTest := Primrec.dom_bool _

private theorem primrec_allTests : Primrec allTests :=
  Primrec.list_foldr Primrec.id (Primrec.const (constantTest true))
    (FiniteOracleTest.primrec_conj.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

private theorem primrec_positionTest :
    Primrec (fun q : Certificate × (ℕ × ℕ) => positionTest q.1 q.2.1 q.2.2) := by
  have hu : Primrec (fun q : Certificate × (ℕ × ℕ) => q.1) := Primrec.fst
  have hv : Primrec (fun q : Certificate × (ℕ × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun q : Certificate × (ℕ × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
  have hb := (Primrec.list_getD false).comp (Primrec.fst.comp hu) hi
  have hw := (Primrec.list_getD (0, 0)).comp
    (Primrec.snd.comp (Primrec.snd.comp hu)) hi
  have hp := Primrec₂.natPair.comp hi hi
  have hpos := primrec_approximationTest.comp
    (hp.pair ((Primrec.fst.comp hw).pair (Primrec.snd.comp hw)))
  have hn := Primrec.unpair.comp hv
  have hneg := FiniteOracleTest.primrec_neg.comp
    (primrec_approximationTest.comp (hp.pair hn))
  apply (hb.cond hpos hneg).of_eq
  intro q
  cases hh : q.1.1.getD q.2.2 false <;>
    simp only [positionTest, hh, Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Bool.cond_true]

private theorem primrec_sigmaTest :
    Primrec (fun q : ℕ × (Certificate × ℕ) => sigmaTest q.1 q.2.1 q.2.2) := by
  have hu : Primrec (fun q : ℕ × (Certificate × ℕ) => q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun q : ℕ × (Certificate × ℕ) => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have ht := Primrec.fst.comp hu
  have hw := Primrec.snd.comp (Primrec.snd.comp hu)
  have hf := Primrec.fst.comp (Primrec.snd.comp hu)
  have hn := Primrec.list_length.comp ht
  have hlen := (Primrec.eq.comp (Primrec.list_length.comp hw) hn).decide
  have hr := Primrec.option_isSome.comp (primrec_tableRun.comp
    (ht.pair ((Primrec₂.natPair.comp Primrec.fst Primrec.fst).pair hf)))
  have hguard := primrec_constantTest.comp (Primrec.and.comp hlen hr)
  have htests : Primrec (fun q : ℕ × (Certificate × ℕ) =>
      (List.range q.2.1.1.length).map (positionTest q.2.1 q.2.2)) :=
    Primrec.list_map (Primrec.list_range.comp hn)
      (primrec_positionTest.comp ((hu.comp Primrec.fst).pair
        ((hv.comp Primrec.fst).pair Primrec.snd))).to₂
  exact FiniteOracleTest.primrec_conj.comp hguard (primrec_allTests.comp htests)

/-- Decode finite certificate data; malformed codes have a separate rejection guard. -/
def readCertificate (u : ℕ) : Certificate :=
  (Encodable.decode u).getD ([], 0, [])

/-- The fixed natural-number Sigma-two matrix rejects malformed encodings. -/
noncomputable def sigmaMatrix (e u v : ℕ) : FiniteOracleTest :=
  FiniteOracleTest.conj
    (constantTest (Encodable.decode (α := Certificate) u).isSome)
    (sigmaTest e (readCertificate u) v)

/-- The requested fixed Pi-two matrix is the finite complement. -/
noncomputable def matrix (e u v : ℕ) : FiniteOracleTest :=
  FiniteOracleTest.neg (sigmaMatrix e u v)

private theorem primrec_sigmaMatrix :
    Primrec (fun q : ℕ × (ℕ × ℕ) => sigmaMatrix q.1 q.2.1 q.2.2) := by
  have hd : Primrec (fun q : ℕ × (ℕ × ℕ) =>
      Encodable.decode (α := Certificate) q.2.1) :=
    Primrec.decode.comp (Primrec.fst.comp Primrec.snd)
  have hr := Primrec.option_getD.comp hd (Primrec.const ([], 0, []))
  have h := FiniteOracleTest.primrec_conj.comp
    (primrec_constantTest.comp (Primrec.option_isSome.comp hd))
    (primrec_sigmaTest.comp (Primrec.fst.pair
      (hr.pair (Primrec.snd.comp Primrec.snd))))
  exact h.of_eq (fun q ↦ rfl)

theorem primrec_matrix :
    Primrec (fun q : ℕ × (ℕ × ℕ) => matrix q.1 q.2.1 q.2.2) :=
  FiniteOracleTest.primrec_neg.comp primrec_sigmaMatrix

theorem mem_doubleJump_iff_sigmaMatrix (A : Set ℕ) (e : ℕ) :
    e ∈ setJump (setJump A) ↔
      ∃ u, ∀ v, FiniteOracleTest.eval (setReal A) (sigmaMatrix e u v) = true := by
  rw [mem_doubleJump_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Encodable.encode u, ?_⟩
    intro v
    simpa [sigmaMatrix, readCertificate] using hu v
  · rintro ⟨u, hu⟩
    refine ⟨readCertificate u, ?_⟩
    intro v
    have h := hu v
    simp only [sigmaMatrix, FiniteOracleTest.eval_conj, eval_constantTest,
      Bool.and_eq_true] at h
    exact h.2

/-- Uniform Pi-two nonmembership for every classical set oracle, with no
presentation or effectiveness hypothesis. -/
theorem not_mem_doubleJump_iff (A : Set ℕ) (e : ℕ) :
    e ∉ setJump (setJump A) ↔
      ∀ u, ∃ v, FiniteOracleTest.eval (setReal A) (matrix e u v) = true := by
  classical
  rw [mem_doubleJump_iff_sigmaMatrix]
  simp [matrix]

/-- The same fixed matrix interpreted in the existing Boolean formula syntax. -/
theorem not_mem_doubleJump_iff_asFormula (A : Set ℕ) (e : ℕ) :
    e ∉ setJump (setJump A) ↔
      ∀ u, ∃ v, (FiniteOracleTest.asFormula (matrix e u v)).eval (setReal A) = true := by
  simpa only [FiniteOracleTest.asFormula_eval] using not_mem_doubleJump_iff A e

end DoubleJumpNormalForm
end TuringJump.Forcing
