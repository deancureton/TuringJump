module

public import TuringJump.Coding.Index.Presentation
public import TuringJump.Computability.QuantifierJump

/-! Uniform decisions for actual total-binary indices and their guarded order.
All numeric parameters are inputs to one program at each quantifier stage. -/

@[expose] public section

namespace TuringJump.Coding

/-- The actual iterated characteristic-oracle jump. -/
def jumpOracle : ℕ → Set ℕ → Set ℕ
  | 0, Y => Y
  | n + 1, Y => setJump (jumpOracle n Y)

theorem exists_totalBinaryDecision (Y : Set ℕ) :
    ∃ d : ℕ → Bool, ComputableIn {oracle (jumpOracle 2 Y)} d ∧
      ∀ e, d e = true ↔ TotalBinary Y e := by
  have hp : Primrec (fun p : ℕ × ℕ => (p.1.unpair.1,(p.1.unpair.2,p.2))) :=
    ((Primrec.fst.comp Primrec.unpair).comp .fst).pair
      (((Primrec.snd.comp Primrec.unpair).comp .fst).pair .snd)
  obtain ⟨a,ha,hta⟩ := computableIn_jump_exists_bool
    (computableIn_comp_general (computableIn_totalBinaryTest Y) hp.computableIn)
  have hpair : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := Primrec₂.natPair
  obtain ⟨b,hb,htb⟩ := computableIn_jump_forall_bool
    (computableIn_comp_general ha hpair.computableIn)
  refine ⟨b,hb,fun e => ?_⟩
  rw [htb, totalBinary_iff]
  simp only [hta, Nat.unpair_pair]

/-- One Boolean decision procedure for all indices, using the second jump. -/
noncomputable def totalBinaryDecision (Y : Set ℕ) : ℕ → Bool :=
  (exists_totalBinaryDecision Y).choose

theorem computableIn_totalBinaryDecision (Y : Set ℕ) :
    ComputableIn {oracle (jumpOracle 2 Y)} (totalBinaryDecision Y) :=
  (exists_totalBinaryDecision Y).choose_spec.1

theorem totalBinaryDecision_eq_true_iff (Y : Set ℕ) (e : ℕ) :
    totalBinaryDecision Y e = true ↔ TotalBinary Y e :=
  (exists_totalBinaryDecision Y).choose_spec.2 e

theorem exists_orderDecision (Y : Set ℕ) :
    ∃ d : ℕ → Bool, ComputableIn {oracle (jumpOracle 3 Y)} d ∧
      ∀ e f, d (Nat.pair e f) = true ↔
        ∃ k, ∀ n, ∃ w, orderTest Y (e,(f,(k,(n,w)))) = true := by
  -- Prefixes are packed left-associatively: (((e,f),k),n).
  have hu : Primrec (fun p : ℕ × ℕ => p.1.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).comp .fst
  have hv : Primrec (fun p : ℕ × ℕ => p.1.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp .fst
  have hk := (Primrec.snd.comp Primrec.unpair).comp hu
  have hef := (Primrec.fst.comp Primrec.unpair).comp hu
  have he := (Primrec.fst.comp Primrec.unpair).comp hef
  have hf := (Primrec.snd.comp Primrec.unpair).comp hef
  have hp := he.pair (hf.pair (hk.pair (hv.pair (Primrec.snd))))
  obtain ⟨a,ha,hta⟩ := computableIn_jump_exists_bool
    (computableIn_comp_general (computableIn_orderTest Y) hp.computableIn)
  have hpair : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := Primrec₂.natPair
  obtain ⟨b,hb,htb⟩ := computableIn_jump_forall_bool
    (computableIn_comp_general ha hpair.computableIn)
  obtain ⟨c,hc,htc⟩ := computableIn_jump_exists_bool
    (computableIn_comp_general hb hpair.computableIn)
  refine ⟨c,hc,fun e f => ?_⟩
  simp only [htc, htb, hta, Nat.unpair_pair]

/-- A single third-jump program on pairs of indices, including unguarded ones. -/
noncomputable def orderDecision (Y : Set ℕ) (p : ℕ × ℕ) : Bool :=
  (exists_orderDecision Y).choose (Nat.pair p.1 p.2)

theorem computableIn_orderDecision (Y : Set ℕ) :
    ComputableIn {oracle (jumpOracle 3 Y)} (orderDecision Y) := by
  unfold orderDecision
  exact computableIn_comp_general (exists_orderDecision Y).choose_spec.1
    Primrec₂.natPair.computableIn

/-- Exact unguarded Sigma-three specification, for every numeric index pair. -/
theorem orderDecision_eq_true_iff (Y : Set ℕ) (e f : ℕ) :
    orderDecision Y (e,f) = true ↔
      ∃ d, ∀ n, ∃ w, orderTest Y (e,(f,(d,(n,w)))) = true :=
  (exists_orderDecision Y).choose_spec.2 e f

/-- On actual total-binary indices the decision is exactly set reducibility. -/
theorem orderDecision_eq_true_iff_reducible (Y : Set ℕ) (e f : ℕ)
    (he : TotalBinary Y e) (hf : TotalBinary Y f) :
    orderDecision Y (e,f) = true ↔
      SetReducible (indexedSet Y e) (indexedSet Y f) :=
  (orderDecision_eq_true_iff Y e f).trans (indexedSet_reducible_iff Y e f he hf).symm

end TuringJump.Coding
