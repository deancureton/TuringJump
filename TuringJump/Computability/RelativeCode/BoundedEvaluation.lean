module

public import TuringJump.Computability.List
public import TuringJump.Computability.RelativeCode.Operations
public import Mathlib.Data.Finset.Union
public import TuringJump.Computability.Oracle.Closure

/-! # Bounded relative evaluation

The oracle is supplied as a total function. Fuel bounds the computation, not the
oracle values. No effectiveness of the uniform evaluator is assumed.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.RelativeCode

/-- Sequential bounded minimization. An undefined earlier test prevents success. -/
def findZero : ℕ → (ℕ → Option ℕ) → Option ℕ
  | 0, _ => none
  | k + 1, f => do
      let z ← f 0
      if z = 0 then some 0 else Nat.succ <$> findZero k (fun n => f (n + 1))

/-- A successful bounded search includes all preceding, nonzero tests. -/
theorem mem_findZero {k : ℕ} {f : ℕ → Option ℕ} {y : ℕ} :
    y ∈ findZero k f ↔ y < k ∧ f y = some 0 ∧
      ∀ i < y, ∃ z, f i = some z ∧ z ≠ 0 := by
  induction k generalizing f y with
  | zero => simp [findZero]
  | succ k ih =>
    cases h : f 0 with
    | none =>
      simp only [findZero, Option.bind_eq_bind, h, Option.bind_none, Option.not_mem_none, false_iff,
        not_and]
      intro hy hz hall
      cases y with
      | zero => simp_all
      | succ y => obtain ⟨z, hz, _⟩ := hall 0 (by omega); simp_all
    | some z =>
      by_cases hz : z = 0
      · subst z
        simp only [findZero, Option.bind_eq_bind, h, Option.bind_some, ↓reduceIte, Option.mem_def, Option.some_inj]
        constructor
        · intro he; subst y; exact ⟨by omega, h, by simp⟩
        · rintro ⟨_, _, hall⟩
          by_contra he
          have hy0 : y ≠ 0 := fun e => he e.symm
          obtain ⟨z, hh, hn⟩ := hall 0 (by omega)
          simp_all
      · simp only [findZero, Option.bind_eq_bind, h, Option.bind_some, hz, ↓reduceIte,
          Option.map_eq_map, Option.mem_def, Option.map_eq_some_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          obtain ⟨hi, hf, hall⟩ := ih.mp hi
          refine ⟨by omega, hf, ?_⟩
          intro j hj
          cases j with
          | zero => exact ⟨z, h, hz⟩
          | succ j => exact hall j (by omega)
        · rintro ⟨hy, hf, hall⟩
          cases y with
          | zero => simp_all
          | succ y =>
            refine ⟨y, ih.mpr ⟨by omega, hf, ?_⟩, rfl⟩
            intro i hi
            exact hall (i + 1) (by omega)

/-- Every recursive call consumes fuel, including syntax descent. -/
def evalFuel (g : ℕ → ℕ) : ℕ → RelativeCode → ℕ → Option ℕ
  | 0, _, _ => none
  | k + 1, c, n =>
    match c with
    | zero => some 0
    | succ => some (n + 1)
    | left => some n.unpair.1
    | right => some n.unpair.2
    | oracle => some (g n)
    | pair c d => Nat.pair <$> evalFuel g k c n <*> evalFuel g k d n
    | comp c d => evalFuel g k d n >>= evalFuel g k c
    | prec c d =>
        n.unpair.2.rec (evalFuel g k c n.unpair.1) fun y ih => do
          let i ← ih
          evalFuel g k d (Nat.pair n.unpair.1 (Nat.pair y i))
    | rfind c => findZero k (fun m => evalFuel g k c (Nat.pair n m))

/-- Bounded relative evaluation never produces a spurious answer. -/
theorem evalFuel_sound (g : ℕ → ℕ) {k : ℕ} {c : RelativeCode} {n y : ℕ}
    (hy : y ∈ evalFuel g k c n) : y ∈ eval (fun n => Part.some (g n)) c n := by
  induction k generalizing c n y with
  | zero => simp [evalFuel] at hy
  | succ k ih =>
    cases c with
    | zero =>
      change y ∈ Part.some 0
      simpa [evalFuel, eq_comm] using hy
    | succ => simpa [evalFuel, eval, pure, PFun.pure, PFun.coe_val, Part.mem_some_iff, eq_comm] using hy
    | left => simpa [evalFuel, eval, pure, PFun.pure, PFun.coe_val, Part.mem_some_iff, eq_comm] using hy
    | right => simpa [evalFuel, eval, pure, PFun.pure, PFun.coe_val, Part.mem_some_iff, eq_comm] using hy
    | oracle => simpa [evalFuel, eval, pure, PFun.pure, PFun.coe_val, Part.mem_some_iff, eq_comm] using hy
    | pair c d =>
      simp only [evalFuel, seq_eq_bind_map, Option.bind_eq_bind, Option.map_eq_map,
        Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hy
      simp only [eval, seq_eq_bind_map, Part.bind_eq_bind, Part.map_eq_map,
        Part.mem_bind_iff, Part.mem_map_iff]
      exact ⟨Nat.pair a, ⟨a, ih ha, rfl⟩, b, ih hb, rfl⟩
    | comp c d =>
      obtain ⟨a, ha, hy⟩ := Option.bind_eq_some_iff.mp hy
      exact Part.mem_bind_iff.mpr ⟨a, ih ha, ih hy⟩
    | prec c d =>
      simp only [evalFuel, eval] at hy ⊢
      generalize he : n.unpair.2 = m at hy ⊢
      clear he
      induction m generalizing y with
      | zero => exact ih hy
      | succ m hm =>
        obtain ⟨a, ha, hy⟩ := Option.bind_eq_some_iff.mp hy
        exact Part.mem_bind_iff.mpr ⟨a, hm ha, ih hy⟩
    | rfind c =>
      obtain ⟨_, hz, hall⟩ := mem_findZero.mp hy
      apply Nat.mem_rfind.mpr
      constructor
      · exact (Part.mem_map_iff _).mpr ⟨0, ih hz, by simp⟩
      · intro i hi
        obtain ⟨z, hz, hn⟩ := hall i hi
        exact (Part.mem_map_iff _).mpr ⟨z, ih hz, by simp [hn]⟩

/-- Sequential search preserves successful results under extension of its tests. -/
theorem findZero_mono {k l : ℕ} {f h : ℕ → Option ℕ} (hkl : k ≤ l)
    (hfh : ∀ n z, z ∈ f n → z ∈ h n) {y : ℕ} (hy : y ∈ findZero k f) :
    y ∈ findZero l h := by
  obtain ⟨hy, hz, hall⟩ := mem_findZero.mp hy
  refine mem_findZero.mpr ⟨by omega, hfh y 0 hz, ?_⟩
  intro i hi
  obtain ⟨z, hz, hn⟩ := hall i hi
  exact ⟨z, hfh i z hz, hn⟩

/-- Adding fuel preserves every successful bounded computation. -/
theorem evalFuel_mono (g : ℕ → ℕ) {k l : ℕ} (hkl : k ≤ l)
    {c : RelativeCode} {n y : ℕ} (hy : y ∈ evalFuel g k c n) :
    y ∈ evalFuel g l c n := by
  induction k generalizing l c n y with
  | zero => simp [evalFuel] at hy
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      have hkl : k ≤ l := by omega
      cases c with
      | zero | succ | left | right | oracle => exact hy
      | pair c d =>
        simp only [evalFuel, seq_eq_bind_map, Option.bind_eq_bind, Option.map_eq_map,
          Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy ⊢
        obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hy
        exact ⟨Nat.pair a, ⟨a, ih hkl ha, rfl⟩, b, ih hkl hb, rfl⟩
      | comp c d =>
        obtain ⟨a, ha, hy⟩ := Option.bind_eq_some_iff.mp hy
        exact Option.bind_eq_some_iff.mpr ⟨a, ih hkl ha, ih hkl hy⟩
      | prec c d =>
        simp only [evalFuel] at hy ⊢
        generalize he : n.unpair.2 = m at hy ⊢
        clear he
        induction m generalizing y with
        | zero => exact ih hkl hy
        | succ m hm =>
          obtain ⟨a, ha, hy⟩ := Option.bind_eq_some_iff.mp hy
          exact Option.bind_eq_some_iff.mpr ⟨a, hm ha, ih hkl hy⟩
      | rfind c => exact findZero_mono hkl (fun _ _ => ih hkl) hy

private theorem finite_bound {P : ℕ → ℕ → Prop}
    (hm : ∀ {k l i}, k ≤ l → P k i → P l i) (b : ℕ)
    (h : ∀ i < b, ∃ k, P k i) : ∃ k, ∀ i < b, P k i := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨k, hk⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨l, hl⟩ := h b (by omega)
    refine ⟨max k l, fun i hi => ?_⟩
    by_cases hib : i < b
    · exact hm (le_max_left _ _) (hk i hib)
    · have : i = b := by omega
      subst i
      exact hm (le_max_right _ _) hl

/-- Every successful computation is witnessed by finite fuel. -/
theorem evalFuel_complete (g : ℕ → ℕ) {c : RelativeCode} {n y : ℕ}
    (hy : y ∈ eval (fun n => Part.some (g n)) c n) :
    ∃ k, y ∈ evalFuel g k c n := by
  induction c generalizing n y with
  | zero =>
    have : y = 0 := by
      change y ∈ Part.some 0 at hy
      exact Part.mem_some_iff.mp hy
    subst y; exact ⟨1, rfl⟩
  | succ =>
    have : y = n + 1 := by simpa [eval] using hy
    subst y; exact ⟨1, rfl⟩
  | left =>
    have : y = n.unpair.1 := by simpa [eval] using hy
    subst y; exact ⟨1, rfl⟩
  | right =>
    have : y = n.unpair.2 := by simpa [eval] using hy
    subst y; exact ⟨1, rfl⟩
  | oracle =>
    have : y = g n := by simpa [eval] using hy
    subst y; exact ⟨1, rfl⟩
  | pair c d hc hd =>
    simp only [eval, seq_eq_bind_map, Part.bind_eq_bind, Part.map_eq_map,
      Part.mem_bind_iff, Part.mem_map_iff] at hy
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hy
    obtain ⟨k, hk⟩ := hc ha
    obtain ⟨l, hl⟩ := hd hb
    refine ⟨max k l + 1, ?_⟩
    simp only [evalFuel, seq_eq_bind_map, Option.bind_eq_bind, Option.map_eq_map,
      Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact ⟨Nat.pair a, ⟨a, evalFuel_mono g (le_max_left _ _) hk, rfl⟩,
      b, evalFuel_mono g (le_max_right _ _) hl, rfl⟩
  | comp c d hc hd =>
    obtain ⟨a, ha, hy⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨k, hk⟩ := hd ha
    obtain ⟨l, hl⟩ := hc hy
    exact ⟨max k l + 1, Option.bind_eq_some_iff.mpr
      ⟨a, evalFuel_mono g (le_max_left _ _) hk, evalFuel_mono g (le_max_right _ _) hl⟩⟩
  | prec c d hc hd =>
    rcases he : Nat.unpair n with ⟨a, m⟩
    have hn : Nat.pair a m = n := by simpa [he] using Nat.pair_unpair n
    rw [← hn] at hy ⊢
    clear hn he n
    simp only [eval, Nat.unpair_pair] at hy
    induction m generalizing y with
    | zero =>
      obtain ⟨k, hk⟩ := hc hy
      exact ⟨k + 1, by simpa [evalFuel, Nat.unpair_pair] using hk⟩
    | succ m hm =>
      obtain ⟨z, hz, hy⟩ := Part.mem_bind_iff.mp hy
      obtain ⟨k, hk⟩ := hm hz
      obtain ⟨l, hl⟩ := hd hy
      have hk' := evalFuel_mono g (Nat.le_succ_of_le (le_max_left k l)) hk
      refine ⟨max k l + 1, ?_⟩
      simp only [evalFuel, Nat.unpair_pair] at hk' ⊢
      exact Option.bind_eq_some_iff.mpr
        ⟨z, hk', evalFuel_mono g (le_max_right _ _) hl⟩
  | rfind c hc =>
    have hh := Nat.mem_rfind.mp hy
    have ht : ∀ i < y + 1, ∃ z, z ∈ eval (fun n => Part.some (g n)) c (Nat.pair n i) ∧
        (if i = y then z = 0 else z ≠ 0) := by
      intro i hi
      by_cases he : i = y
      · subst i
        obtain ⟨z, hz, he⟩ := (Part.mem_map_iff _).mp hh.1
        exact ⟨z, hz, by simpa using he⟩
      · obtain ⟨z, hz, hz0⟩ := (Part.mem_map_iff _).mp (hh.2 (by omega : i < y))
        exact ⟨z, hz, by simpa [he] using hz0⟩
    choose z hz using ht
    obtain ⟨k, hk⟩ := finite_bound
      (P := fun k i => ∀ hi : i < y + 1, z i hi ∈ evalFuel g k c (Nat.pair n i))
      (fun h hh hi => evalFuel_mono g h (hh hi)) (y + 1) (by
        intro i hi
        obtain ⟨k, hk⟩ := hc (hz i hi).1
        exact ⟨k, fun _ => hk⟩)
    refine ⟨max k (y + 1) + 1, mem_findZero.mpr ⟨by omega, ?_, ?_⟩⟩
    · have hh := evalFuel_mono g (le_max_left k (y + 1)) (hk y (by omega) (by omega))
      have hz0 : z y (by omega) = 0 := by simpa using (hz y (by omega)).2
      simpa [hz0] using hh
    · intro i hi
      refine ⟨z i (by omega), evalFuel_mono g (le_max_left k (y + 1))
        (hk i (by omega) (by omega)), ?_⟩
      simpa [Nat.ne_of_lt hi] using (hz i (by omega)).2

/-- Exact bounded characterization of the original evaluator for total oracles. -/
theorem mem_eval_iff_evalFuel (g : ℕ → ℕ) (c : RelativeCode) (n y : ℕ) :
    y ∈ eval (fun n => Part.some (g n)) c n ↔ ∃ k, y ∈ evalFuel g k c n :=
  ⟨evalFuel_complete g, fun ⟨_, h⟩ => evalFuel_sound g h⟩

/-- Unbounded evaluation is minimization over the explicit fuel evaluator. -/
theorem eval_eq_rfindOpt_evalFuel (g : ℕ → ℕ) (c : RelativeCode) (n : ℕ) :
    eval (fun n => Part.some (g n)) c n = Nat.rfindOpt (fun k => evalFuel g k c n) := by
  apply Part.ext
  intro y
  exact (mem_eval_iff_evalFuel g c n y).trans
    (Nat.rfindOpt_mono (fun h => evalFuel_mono g h)).symm

/-- The same exact minimization formula for the existing natural-number indices. -/
theorem evalNat_eq_rfindOpt_evalFuel (g : ℕ → ℕ) (e n : ℕ) :
    evalNat (fun n => Part.some (g n)) e n =
      Nat.rfindOpt (fun k => evalFuel g k (ofNat e) n) :=
  eval_eq_rfindOpt_evalFuel g (ofNat e) n

/-- Compile a relative program using an actual ordinary program for its oracle.
This is a semantic compiler, unlike the syntax-only numbering `toCode`. -/
def compile (oracleCode : Nat.Partrec.Code) : RelativeCode → Nat.Partrec.Code
  | zero => .zero
  | succ => .succ
  | left => .left
  | right => .right
  | oracle => oracleCode
  | pair c d => .pair (compile oracleCode c) (compile oracleCode d)
  | comp c d => .comp (compile oracleCode c) (compile oracleCode d)
  | prec c d => .prec (compile oracleCode c) (compile oracleCode d)
  | rfind c => .comp (.rfind' (compile oracleCode c)) (.pair .id .zero)

/-- The compiler realizes substitution of the ordinary oracle program. -/
theorem eval_compile (oracleCode : Nat.Partrec.Code) (c : RelativeCode) :
    (compile oracleCode c).eval = eval oracleCode.eval c := by
  induction c with
  | zero | succ | left | right | oracle => rfl
  | pair c d hc hd => simp only [compile, Nat.Partrec.Code.eval, eval, hc, hd]
  | comp c d hc hd => simp only [compile, Nat.Partrec.Code.eval, eval, hc, hd]
  | prec c d hc hd => simp only [compile, Nat.Partrec.Code.eval, eval, hc, hd]
  | rfind c hc =>
    funext n
    simp [compile, Nat.Partrec.Code.eval, Nat.Partrec.Code.id, eval, hc,
      Nat.unpaired, Part.map_id', pure, PFun.pure, PFun.coe_val,
      seq_eq_bind_map]

private def searchCode (c : Nat.Partrec.Code) : Nat.Partrec.Code :=
  .comp (.rfind' c) (.pair .id .zero)

private theorem primrec_searchCode : Primrec searchCode :=
  Nat.Partrec.Code.primrec₂_comp.comp Nat.Partrec.Code.primrec_rfind'
    (Primrec.const (Nat.Partrec.Code.pair .id .zero))

private def compileAux (oracleCode c : Nat.Partrec.Code) :
    Nat.Partrec.Code × Nat.Partrec.Code :=
  c.recOn (.zero, .zero) (.succ, .zero) (.left, .zero) (.right, .zero)
    (fun _ _ x y => (.pair x.1 y.1, .zero))
    (fun a _ x y => (.comp x.1 y.1,
      if Encodable.encode a = 0 then searchCode y.1 else .zero))
    (fun _ _ x y => (.prec x.1 y.1, .zero))
    (fun a x => (if Encodable.encode a = 0 then oracleCode else x.2, .zero))

private theorem compileAux_spec (o c : Nat.Partrec.Code) :
    compileAux o c = (compile o (fromCode c),
      match c with
      | .comp .zero d => searchCode (compile o (fromCode d))
      | _ => .zero) := by
  induction c with
  | zero | succ | left | right => rfl
  | pair a b ha hb =>
    simp only [compileAux] at ha hb ⊢
    rw [ha, hb]
    simp [fromCode, compile]
  | prec a b ha hb =>
    simp only [compileAux] at ha hb ⊢
    rw [ha, hb]
    simp [fromCode, compile]
  | comp a b ha hb =>
    cases a <;> simp_all [compileAux, fromCode, compile,
      Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode]
  | rfind' a ha =>
    cases a with
    | comp b d =>
      cases b <;> simp_all [compileAux, fromCode, compile, searchCode,
        Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode]
    | _ => simp_all [compileAux, fromCode, compile, searchCode,
        Nat.Partrec.Code.encodeCode_eq, Nat.Partrec.Code.encodeCode]

private theorem primrec_compileAux : Primrec₂ compileAux := by
  apply Primrec₂.mk
  unfold compileAux
  apply Nat.Partrec.Code.primrec_recOn
    (α := Nat.Partrec.Code × Nat.Partrec.Code)
    (σ := Nat.Partrec.Code × Nat.Partrec.Code) Primrec.snd
    (Primrec.const (.zero, .zero)) (Primrec.const (.succ, .zero))
    (Primrec.const (.left, .zero)) (Primrec.const (.right, .zero))
  · exact (Nat.Partrec.Code.primrec₂_pair.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
        (Primrec.const Nat.Partrec.Code.zero)
  · exact (Nat.Partrec.Code.primrec₂_comp.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
      (Primrec.ite
        (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
        (primrec_searchCode.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.const Nat.Partrec.Code.zero))
  · exact (Nat.Partrec.Code.primrec₂_prec.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
        (Primrec.const Nat.Partrec.Code.zero)
  · exact (Primrec.ite
      (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
      (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.const Nat.Partrec.Code.zero)

/-- Compilation is effective jointly in the replacement oracle and the raw syntax. -/
private theorem primrec_compile_fromCode :
    Primrec₂ (fun o c : Nat.Partrec.Code => compile o (fromCode c)) :=
  ((Primrec.fst.comp primrec_compileAux).of_eq fun p =>
    congrArg Prod.fst (compileAux_spec p.1 p.2)).to₂

/-- Compilation respects the project's existing natural-number enumeration. -/
theorem primrec_compile_ofNat :
    Primrec₂ (fun (o : Nat.Partrec.Code) (e : ℕ) => compile o (ofNat e)) := by
  simpa only [ofNat_eq_fromCode] using
    (primrec_compile_fromCode.comp Primrec.fst
      ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)).to₂

private def FinitePartialUse {α : Type} (F : (ℕ →. ℕ) → Part α) : Prop :=
  ∀ g y, y ∈ F g → ∃ s : Finset ℕ, ∀ h, (∀ n ∈ s, h n = g n) → y ∈ F h

private theorem finitePartialUse_const {α : Type} (p : Part α) : FinitePartialUse (fun _ => p) := by
  intro g y hy
  exact ⟨∅, fun _ _ => hy⟩

private theorem finitePartialUse_bind {α β : Type} {F : (ℕ →. ℕ) → Part α}
    {G : (ℕ →. ℕ) → α → Part β} (hf : FinitePartialUse F)
    (hg : ∀ a, FinitePartialUse (fun g => G g a)) :
    FinitePartialUse (fun g => F g >>= G g) := by
  intro g y hy
  obtain ⟨a, ha, hy⟩ := Part.mem_bind_iff.mp hy
  obtain ⟨s, hs⟩ := hf g a ha
  obtain ⟨t, ht⟩ := hg a g y hy
  exact ⟨s ∪ t, fun h hh => Part.mem_bind_iff.mpr
    ⟨a, hs h (fun n hn => hh n (Finset.mem_union_left t hn)),
      ht h (fun n hn => hh n (Finset.mem_union_right s hn))⟩⟩

private theorem finitePartialUse_map {α β : Type} {F : (ℕ →. ℕ) → Part α}
    (f : α → β) (hf : FinitePartialUse F) : FinitePartialUse (fun g => f <$> F g) := by
  intro g y hy
  obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff f).mp hy
  obtain ⟨s, hs⟩ := hf g a ha
  exact ⟨s, fun h hh => (Part.mem_map_iff f).mpr ⟨a, hs h hh, rfl⟩⟩

private theorem finitePartialUse_rfind {F : (ℕ →. ℕ) → ℕ → Part Bool}
    (hf : ∀ n, FinitePartialUse (fun g => F g n)) : FinitePartialUse (fun g => Nat.rfind (F g)) := by
  intro g y hy
  have hy' := Nat.mem_rfind.mp hy
  have hex : ∀ n ∈ Finset.range (y + 1), ∃ s : Finset ℕ, ∀ h,
      (∀ k ∈ s, h k = g k) → (if n = y then true else false) ∈ F h n := by
    intro n hn
    apply hf n g
    split
    · next e => simpa [e] using hy'.1
    · next e => exact hy'.2 (by have := Finset.mem_range.mp hn; omega)
  choose s hs using hex
  refine ⟨(Finset.range (y + 1)).biUnion (fun n => if hn : n ∈ Finset.range (y + 1)
    then s n hn else ∅), ?_⟩
  intro h hh
  have all (n) (hn : n ∈ Finset.range (y + 1)) :
      (if n = y then true else false) ∈ F h n := by
    apply hs n hn h
    intro k hk
    apply hh k
    exact Finset.mem_biUnion.mpr ⟨n, hn, by simpa [hn] using hk⟩
  apply Nat.mem_rfind.mpr
  constructor
  · simpa using all y (by simp)
  · intro n hn
    simpa [Nat.ne_of_lt hn] using all n (by simpa using Nat.lt_succ_of_lt hn)

/-- A successful computation is preserved by arbitrary partial oracles agreeing on finite support. -/
theorem eval_finite_partial_use (c : RelativeCode) (g : ℕ →. ℕ) {x y : ℕ}
    (hy : y ∈ eval g c x) :
    ∃ s : Finset ℕ, ∀ h : ℕ →. ℕ, (∀ n ∈ s, h n = g n) →
      y ∈ eval h c x := by
  have main : ∀ c x, FinitePartialUse (fun g => eval g c x) := by
    intro c
    induction c with
    | zero => intro x; exact finitePartialUse_const _
    | succ => intro x; exact finitePartialUse_const _
    | left => intro x; exact finitePartialUse_const _
    | right => intro x; exact finitePartialUse_const _
    | oracle =>
      intro x g y hy
      refine ⟨{x}, ?_⟩
      intro h hh
      simpa [eval, hh x (by simp)] using hy
    | pair c d hc hd =>
      intro x
      change FinitePartialUse (fun g => Nat.pair <$> eval _ c x <*> eval _ d x)
      simpa only [seq_eq_bind_map] using
        finitePartialUse_bind (finitePartialUse_map Nat.pair (hc x)) (fun f => finitePartialUse_map f (hd x))
    | comp c d hc hd => intro x; exact finitePartialUse_bind (hd x) hc
    | prec c d hc hd =>
      intro x
      rcases he : Nat.unpair x with ⟨a, n⟩
      have hx : Nat.pair a n = x := by simpa [he] using Nat.pair_unpair x
      rw [← hx]
      simp only [eval, Nat.unpair_pair]
      change FinitePartialUse (fun g => n.rec (eval g c a)
        (fun k ih => ih >>= fun i => eval g d (Nat.pair a (Nat.pair k i))))
      clear he hx
      induction n with
      | zero => exact hc a
      | succ n ih => exact finitePartialUse_bind ih (fun i => hd _)
    | rfind c hc => intro x; exact finitePartialUse_rfind (fun n => finitePartialUse_map _ (hc _))
  exact main c x g y hy


def tableLookup (p : ℕ) : Option ℕ :=
  (Encodable.decode (α := List ℕ) p.unpair.1).bind (fun l => l[p.unpair.2]?)

theorem primrec_tableLookup : Primrec tableLookup :=
  Primrec.option_bind
    (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.list_getElem?.comp Primrec.snd
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).to₂

noncomputable def lookupCode : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Computable.ofOption primrec_tableLookup.to_comp)))

private theorem eval_lookupCode : lookupCode.eval = fun p => (tableLookup p : Part ℕ) :=
  Classical.choose_spec (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Computable.ofOption primrec_tableLookup.to_comp)))

/-- Ordinary code for a finite partial oracle; outside the table it diverges. -/
noncomputable def tableCode (l : List ℕ) : Nat.Partrec.Code :=
  .comp lookupCode (.pair (.const (Encodable.encode l)) .id)

theorem eval_tableCode (l : List ℕ) : (tableCode l).eval = fun n => (l[n]? : Part ℕ) := by
  funext n
  simp [tableCode, Nat.Partrec.Code.eval, Nat.Partrec.Code.id, eval_lookupCode,
    tableLookup, Nat.Partrec.Code.eval_const, PFun.coe_val,
    seq_eq_bind_map]

/-- Finite partial oracle tables have effectively computable ordinary code. -/
theorem primrec_tableCode : Primrec tableCode :=
  Nat.Partrec.Code.primrec₂_comp.comp (Primrec.const lookupCode)
    (Nat.Partrec.Code.primrec₂_pair.comp
      (Nat.Partrec.Code.primrec_const.comp Primrec.encode) (Primrec.const Nat.Partrec.Code.id))

/-- Extending an oracle preserves each already successful computation. -/
theorem eval_mono_oracle {g h : ℕ →. ℕ}
    (hgh : ∀ n z, z ∈ g n → z ∈ h n) (c : RelativeCode) {n y : ℕ}
    (hy : y ∈ eval g c n) : y ∈ eval h c n := by
  induction c generalizing n y with
  | zero | succ | left | right => exact hy
  | oracle => exact hgh n y hy
  | pair c d hc hd =>
    simp only [eval, seq_eq_bind_map, Part.bind_eq_bind, Part.map_eq_map,
      Part.mem_bind_iff, Part.mem_map_iff] at hy ⊢
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hy
    exact ⟨Nat.pair a, ⟨a, hc ha, rfl⟩, b, hd hb, rfl⟩
  | comp c d hc hd =>
    obtain ⟨a, ha, hy⟩ := Part.mem_bind_iff.mp hy
    exact Part.mem_bind_iff.mpr ⟨a, hd ha, hc hy⟩
  | prec c d hc hd =>
    simp only [eval] at hy ⊢
    generalize he : n.unpair.2 = m at hy ⊢
    clear he
    induction m generalizing y with
    | zero => exact hc hy
    | succ m hm =>
      obtain ⟨a, ha, hy⟩ := Part.mem_bind_iff.mp hy
      exact Part.mem_bind_iff.mpr ⟨a, hm ha, hd hy⟩
  | rfind c hc =>
    have hh := Nat.mem_rfind.mp hy
    apply Nat.mem_rfind.mpr
    constructor
    · obtain ⟨z, hz, he⟩ := (Part.mem_map_iff _).mp hh.1
      exact (Part.mem_map_iff _).mpr ⟨z, hc hz, he⟩
    · intro i hi
      obtain ⟨z, hz, he⟩ := (Part.mem_map_iff _).mp (hh.2 hi)
      exact (Part.mem_map_iff _).mpr ⟨z, hc hz, he⟩

/-- Every successful total-oracle computation is already realized by a finite
partial oracle table. -/
theorem eval_prefix_complete (g : ℕ → ℕ) (c : RelativeCode) {n y : ℕ}
    (hy : y ∈ eval (fun n => Part.some (g n)) c n) :
    ∃ k, y ∈ eval (fun n => ((sequencePrefix g k)[n]? : Part ℕ)) c n := by
  obtain ⟨s, hs⟩ := eval_finite_partial_use c _ hy
  refine ⟨s.sup id + 1, hs _ ?_⟩
  intro i hi
  have hi' : i < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  simp [sequencePrefix, hi']

def appendEncodedPrefix (p : ℕ) : ℕ := Encodable.encode
  ((Encodable.decode (α := List ℕ) p.unpair.1).getD [] ++ [p.unpair.2])

theorem primrec_appendEncodedPrefix : Primrec appendEncodedPrefix :=
  Primrec.encode.comp (Primrec.list_concat.comp
    (Primrec.option_getD.comp
      (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const []))
    (Primrec.snd.comp Primrec.unpair))

/-- Reading a finite prefix of a total oracle is an actual relative computation. -/
theorem computableIn_encode_oraclePrefix (g : ℕ → ℕ) :
    ComputableIn {fun n => Part.some (g n)}
      (fun k => Encodable.encode (sequencePrefix g k)) := by
  let step : ℕ → ℕ := fun p => appendEncodedPrefix
    (Nat.pair p.unpair.2.unpair.2 (g p.unpair.2.unpair.1))
  have hg : ComputableIn {fun n => Part.some (g n)} g :=
    RecursiveIn.iff_nat.mpr (.oracle _ (Set.mem_singleton _))
  have hp : Primrec (fun p : ℕ => p.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hq : Primrec (fun p : ℕ => p.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hs : ComputableIn {fun n => Part.some (g n)} step :=
    computableIn_comp primrec_appendEncodedPrefix.computableIn
      (computableIn_pair hp.computableIn (computableIn_comp hg hq.computableIn))
  have hr := computableIn_prec (ComputableIn.const (Encodable.encode ([] : List ℕ))) hs
  have hi : Primrec (fun k : ℕ => Nat.pair 0 k) := Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
  have h := computableIn_comp hr hi.computableIn
  apply h.of_eq
  intro k
  simp only [Nat.unpair_pair, Part.some_inj]
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (Nat.pair 0 (Nat.pair k (Nat.rec (Encodable.encode ([] : List ℕ))
      (fun y ih => step (Nat.pair 0 (Nat.pair y ih))) k))) = _
    rw [ih]
    simp [step, appendEncodedPrefix, sequencePrefix, List.range_succ]

private noncomputable def boundedTableEval (q : ℕ) : Option ℕ :=
  Nat.Partrec.Code.evaln q.unpair.2.unpair.2
    (compile (tableCode ((Encodable.decode (α := List ℕ) q.unpair.1).getD []))
      (ofNat q.unpair.2.unpair.1.unpair.1)) q.unpair.2.unpair.1.unpair.2

private theorem primrec_boundedTableEval : Primrec boundedTableEval := by
  have ht : Primrec (fun q : ℕ => (Encodable.decode (α := List ℕ) q.unpair.1).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const [])
  have hp : Primrec (fun q : ℕ => q.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have he := (Primrec.fst.comp Primrec.unpair).comp hp
  have hn := (Primrec.snd.comp Primrec.unpair).comp hp
  have hk : Primrec (fun q : ℕ => q.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  exact Nat.Partrec.Code.primrec_evaln.comp
    ((hk.pair (primrec_compile_ofNat.comp (primrec_tableCode.comp ht) he)).pair hn)

/-- Search candidates pair a finite partial oracle size with ordinary evaluation fuel. -/
noncomputable def evalApprox (g : ℕ → ℕ) (p s : ℕ) : Option ℕ :=
  Nat.Partrec.Code.evaln s.unpair.2
    (compile (tableCode (sequencePrefix g s.unpair.1)) (ofNat p.unpair.1)) p.unpair.2

/-- Each finite-table candidate is effectively computed using the original oracle. -/
theorem computableIn_encode_evalApprox (g : ℕ → ℕ) :
    ComputableIn {fun n => Part.some (g n)}
      (fun q : ℕ => Encodable.encode (evalApprox g q.unpair.1 q.unpair.2)) := by
  have hsize : Primrec (fun q : ℕ => q.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hrest : Primrec (fun q : ℕ => Nat.pair q.unpair.1 q.unpair.2.unpair.2) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have ht := computableIn_comp (computableIn_encode_oraclePrefix g) hsize.computableIn
  have h := computableIn_comp (Primrec.encode.comp primrec_boundedTableEval).computableIn
    (computableIn_pair ht hrest.computableIn)
  apply h.of_eq
  intro q
  simp [boundedTableEval, evalApprox]

/-- Finite-table evaluation cannot invent an answer of the total oracle program. -/
theorem evalApprox_sound (g : ℕ → ℕ) {p s y : ℕ} (hy : y ∈ evalApprox g p s) :
    y ∈ evalNat (fun n => Part.some (g n)) p.unpair.1 p.unpair.2 := by
  have hh := Nat.Partrec.Code.evaln_sound hy
  rw [eval_compile, eval_tableCode] at hh
  apply eval_mono_oracle (c := ofNat p.unpair.1) (hy := hh)
  intro n z hz
  simp only [getElem?_sequencePrefix] at hz
  split at hz
  · simpa using hz
  · simp at hz

/-- Every actual answer appears in some finite-table, finite-fuel candidate. -/
theorem evalApprox_complete (g : ℕ → ℕ) {p y : ℕ}
    (hy : y ∈ evalNat (fun n => Part.some (g n)) p.unpair.1 p.unpair.2) :
    ∃ s, y ∈ evalApprox g p s := by
  obtain ⟨k, hk⟩ := eval_prefix_complete g (ofNat p.unpair.1) hy
  rw [← eval_tableCode, ← eval_compile] at hk
  obtain ⟨l, hl⟩ := Nat.Partrec.Code.evaln_complete.mp hk
  exact ⟨Nat.pair k l, by simpa [evalApprox] using hl⟩

/-- Exact reduction of uniform relative evaluation to effective finite-table search. -/
theorem evalNat_eq_rfindOpt_evalApprox (g : ℕ → ℕ) (p : ℕ) :
    evalNat (fun n => Part.some (g n)) p.unpair.1 p.unpair.2 =
      Nat.rfindOpt (evalApprox g p) := by
  apply Part.ext
  intro y
  constructor
  · intro hy
    obtain ⟨s, hs⟩ := evalApprox_complete g hy
    have hd := Nat.rfindOpt_dom.mpr ⟨s, y, hs⟩
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hz
    have he := Part.mem_unique hy (evalApprox_sound g ht)
    exact he ▸ hz
  · intro hy
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hy
    exact evalApprox_sound g hs

/-- Uniform evaluation is recursive in the total function oracle. -/
theorem evalNat_recursiveIn_uniform_total (g : ℕ → ℕ) :
    Nat.RecursiveIn {fun n => Part.some (g n)}
      (fun p => evalNat (fun n => Part.some (g n)) p.unpair.1 p.unpair.2) := by
  have hf : ComputableIn₂ {fun n => Part.some (g n)} (evalApprox g) := by
    have h := RecursiveIn.iff_nat.mp (computableIn_encode_evalApprox g)
    simpa [ComputableIn₂, ComputableIn, RecursiveIn] using h
  have h := RecursiveIn.iff_nat.mp (recursiveIn_rfindOpt hf)
  exact h.of_eq (fun p => (evalNat_eq_rfindOpt_evalApprox g p).symm)

/-- Uniform evaluation for a partial-function oracle that is defined everywhere.
The only added hypothesis is totality of the supplied oracle itself. -/
theorem evalNat_recursiveIn_uniform (g : ℕ →. ℕ) (hg : ∀ n, (g n).Dom) :
    Nat.RecursiveIn {g} (fun p => evalNat g p.unpair.1 p.unpair.2) := by
  let g' : ℕ → ℕ := fun n => (g n).get (hg n)
  have he : (fun n => Part.some (g' n)) = g := by
    funext n
    exact (Part.some_get (hg n))
  simpa only [he] using evalNat_recursiveIn_uniform_total g'

end TuringJump.RelativeCode
