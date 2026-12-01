module

public import TuringJump.Coding.Clocks.ComparisonExtension
public import TuringJump.Coding.Clocks.FourClockCoding

/-! Actual finite tail steering on four independent generic input cylinders. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric

/-- An original generic input in the prescribed ordinary-word cylinder. -/
def ClockCylinder (Q : ℕ → Set (List Bool)) (w : List Bool) (H : Set ℕ) : Prop :=
  (∀ i, Meets H (Q i)) ∧ InitialSegment w (setReal H)

def ClockValue (Q : ℕ → Set (List Bool)) (F : Set ℕ → ℕ → ℕ)
    (w : List Bool) (n a : ℕ) : Prop :=
  ∀ H, ClockCylinder Q w H → F H n = a

def ClockUnbounded (Q : ℕ → Set (List Bool)) (F : Set ℕ → ℕ → ℕ)
    (w : List Bool) (n : ℕ) : Prop :=
  ∀ b, ∃ H, ClockCylinder Q w H ∧ b < F H n

/-- Actual earlier decisions and actual large values; this is an explicit hypothesis
which the recovery-clock construction must realize for the same clock. -/
def ClockGrowth (Q : ℕ → Set (List Bool)) (F : Set ℕ → ℕ → ℕ) : Prop :=
  ∀ w, ∃ (n : ℕ) (v : List Bool) (a : ℕ → ℕ), w <+: v ∧
    (∀ i < n, ClockValue Q F v i (a i)) ∧ ClockUnbounded Q F v n

def activeClockIndex (j : ℕ) : Fin 4 := if j.bodd then 1 else 0

def inactiveClockIndex (j : ℕ) : Fin 4 := if j.bodd then 0 else 1

/-- All completions force the output prefix and current alternating-clock value.
The active input is unbounded at that value; all other inputs retain an actual
unbounded argument. This definition alone asserts no realization. -/
def ClockTailInvariant (Q : ℕ → Set (List Bool)) (F : Set ℕ → ℕ → ℕ)
    (j m : ℕ) (u : List Bool) (w : Fin 4 → List Bool) : Prop :=
  u.length = j + 1 ∧
  (∀ H : Fin 4 → Set ℕ, (∀ i, ClockCylinder Q (w i) (H i)) →
    alternatingClock (F (H 0)) (F (H 1)) j = m ∧
    InitialSegment u (setReal (clockReal (F (H 0)) (F (H 1)) (F (H 2)) (F (H 3))))) ∧
  ClockUnbounded Q F (w (activeClockIndex j)) m ∧
  ∃ nOther n₂ n₃, ClockUnbounded Q F (w (inactiveClockIndex j)) nOther ∧
    ClockUnbounded Q F (w 2) n₂ ∧ ClockUnbounded Q F (w 3) n₃

theorem ClockCylinder.mono {Q : ℕ → Set (List Bool)} {v w : List Bool} {H : Set ℕ}
    (h : ClockCylinder Q v H) (hw : w <+: v) : ClockCylinder Q w H :=
  ⟨h.1,h.2.of_prefix hw⟩


/-- Strict increase transports actual unboundedness to later arguments. -/
theorem ClockUnbounded.of_le {Q : ℕ → Set (List Bool)} {F : Set ℕ → ℕ → ℕ}
    (hs : ∀ H, (∀ i, Meets H (Q i)) → StrictMono (F H))
    {w : List Bool} {n k : ℕ} (h : ClockUnbounded Q F w n) (hnk : n ≤ k) :
    ClockUnbounded Q F w k := by
  intro b
  obtain ⟨H,hH,hb⟩ := h b
  exact ⟨H,hH,hb.trans_le ((hs H hH.1).monotone hnk)⟩

/-- Fix one actual large value using continuity, retaining the prescribed word. -/
theorem exists_clock_value_extension
    (Q : ℕ → Set (List Bool)) (F : Set ℕ → ℕ → ℕ)
    (hc : ∀ H, (∀ i, Meets H (Q i)) → ∀ N, ∃ m, ∀ K,
      (∀ i, Meets K (Q i)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (w : List Bool) (n b : ℕ) (hu : ClockUnbounded Q F w n) :
    ∃ v k, w <+: v ∧ b < k ∧ ClockValue Q F v n k := by
  obtain ⟨H,hH,hb⟩ := hu b
  obtain ⟨m,hm⟩ := hc H hH.1 (n+1)
  let v := realPrefix (setReal H) (max w.length m)
  have hwv : w <+: v := hH.2.prefix_realPrefix (Nat.le_max_left _ _)
  refine ⟨v,F H n,hwv,hb,?_⟩
  intro K hK
  exact (hm K hK.1 (hK.2.of_prefix
    ((realPrefix_initialSegment (setReal H) m).prefix_realPrefix
      (by simp only [realPrefix_length]; exact Nat.le_max_right _ _))) n (by omega)).symm

/-- Force either comparison bit using actual unbounded values, then recover
unbounded arguments on both refined comparison inputs by the growth theorem. -/
theorem exists_clock_bit_extension
    (Q : ℕ → Set (List Bool)) (hd : ∀ i, Dense (Q i)) (ho : ∀ i, Open (Q i))
    (F : Set ℕ → ℕ → ℕ)
    (hs : ∀ H, (∀ i, Meets H (Q i)) → StrictMono (F H))
    (hc : ∀ H, (∀ i, Meets H (Q i)) → ∀ N, ∃ m, ∀ K,
      (∀ i, Meets K (Q i)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (hg : ClockGrowth Q F) (c d : List Bool) (nc nd k : ℕ)
    (hck : nc ≤ k) (hdk : nd ≤ k)
    (hu : ClockUnbounded Q F c nc) (hv : ClockUnbounded Q F d nd) (bit : Bool) :
    ∃ c' d' nc' nd', c <+: c' ∧ d <+: d' ∧
      ClockUnbounded Q F c' nc' ∧ ClockUnbounded Q F d' nd' ∧
      ∀ C D, ClockCylinder Q c' C → ClockCylinder Q d' D →
        decide (F C k < F D k) = bit := by
  have compare (a b : List Bool) (n : ℕ) (hn : n ≤ k)
      (hub : ClockUnbounded Q F a n) :=
    exists_clock_comparison_extension Q hd ho F [] a b (by simp) (by simp)
      (fun H hH _ => hs H hH) (fun H hH _ N => by
        obtain ⟨m,hm⟩ := hc H hH N
        exact ⟨m,fun K hK _ hp => hm K hK hp⟩) n k hn
      (fun b => by obtain ⟨H,hH,hb⟩ := hub b; exact ⟨H,hH.1,hH.2,hb⟩)
  have raw : ∃ c' d', c <+: c' ∧ d <+: d' ∧
      ∀ C D, ClockCylinder Q c' C → ClockCylinder Q d' D →
        decide (F C k < F D k) = bit := by
    cases bit
    · obtain ⟨c',d',hcc,hdd,hcomp⟩ := compare c d nc hck hu
      refine ⟨c',d',hcc,hdd,?_⟩
      intro C D hC hD
      exact decide_eq_false (Nat.not_lt_of_ge (hcomp C D hC.1 hD.1 hC.2 hD.2).le)
    · obtain ⟨d',c',hdd,hcc,hcomp⟩ := compare d c nd hdk hv
      refine ⟨c',d',hcc,hdd,?_⟩
      intro C D hC hD
      exact decide_eq_true (hcomp D C hD.1 hC.1 hD.2 hC.2)
  obtain ⟨c₀,d₀,hcc,hdd,hbit⟩ := raw
  obtain ⟨nc',c',ac,hc',_,hu'⟩ := hg c₀
  obtain ⟨nd',d',ad,hd',_,hv'⟩ := hg d₀
  exact ⟨c',d',nc',nd',hcc.trans hc',hdd.trans hd',hu',hv',
    fun C D hC hD => hbit C D (hC.mono hc') (hD.mono hd')⟩

private theorem initialSegment_append_bit {u : List Bool} {X : ℕ → Bool}
    (h : InitialSegment u X) (b : Bool) (hb : X u.length = b) :
    InitialSegment (u ++ [b]) X := by
  intro i hi
  by_cases hu : i < u.length
  · simpa only [List.getElem_append_left hu] using h i hu
  · have he : i = u.length := by simp only [List.length_append,List.length_singleton] at hi; omega
    subst i
    simpa using hb.symm

/-- One actual tail-steering step. Only the active and comparison words change;
the old inactive word supplies the next active unbounded argument. -/
theorem exists_clock_tail_step
    (Q : ℕ → Set (List Bool)) (hd : ∀ i, Dense (Q i)) (ho : ∀ i, Open (Q i))
    (F : Set ℕ → ℕ → ℕ)
    (hs : ∀ H, (∀ i, Meets H (Q i)) → StrictMono (F H))
    (hc : ∀ H, (∀ i, Meets H (Q i)) → ∀ N, ∃ m, ∀ K,
      (∀ i, Meets K (Q i)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (hg : ClockGrowth Q F) (j m : ℕ) (u : List Bool) (w : Fin 4 → List Bool)
    (hi : ClockTailInvariant Q F j m u w) (bit : Bool) :
    ∃ (k : ℕ) (v : Fin 4 → List Bool), (∀ i, w i <+: v i) ∧
      v (inactiveClockIndex j) = w (inactiveClockIndex j) ∧
      ClockTailInvariant Q F (j+1) k (u ++ [bit]) v := by
  classical
  obtain ⟨hlen,hforce,hu,nOther,n₂,n₃,ho',h₂,h₃⟩ := hi
  obtain ⟨va,k,hva,hk,hvalue⟩ := exists_clock_value_extension Q F hc
    (w (activeClockIndex j)) m (max nOther (max n₂ n₃)) hu
  obtain ⟨na,va',aa,hva',_,hua⟩ := hg va
  obtain ⟨c,d,nc,nd,hc',hd',huc,hud,hbit⟩ := exists_clock_bit_extension Q hd ho F hs hc hg
    (w 2) (w 3) n₂ n₃ k (by omega) (by omega) h₂ h₃ bit
  let v : Fin 4 → List Bool := fun i =>
    if i = activeClockIndex j then va' else if i = 2 then c else if i = 3 then d else w i
  have hact : v (activeClockIndex j) = va' := by simp [v]
  have hother : v (inactiveClockIndex j) = w (inactiveClockIndex j) := by
    cases hp : j.bodd <;> simp [v,activeClockIndex,inactiveClockIndex,hp]
  have hv₂ : v 2 = c := by cases hp : j.bodd <;> simp [v,activeClockIndex,hp]
  have hv₃ : v 3 = d := by cases hp : j.bodd <;> simp [v,activeClockIndex,hp]
  have hext : ∀ i, w i <+: v i := by
    intro i
    by_cases ha : i = activeClockIndex j
    · subst i; rw [hact]; exact hva.trans hva'
    · by_cases h2 : i = 2
      · subst i; rw [hv₂]; exact hc'
      · by_cases h3 : i = 3
        · subst i; rw [hv₃]; exact hd'
        · simp [v,ha,h2,h3]
  have hswap : activeClockIndex (j+1) = inactiveClockIndex j := by
    cases hp : j.bodd <;> simp [activeClockIndex,inactiveClockIndex,Nat.bodd_succ,hp]
  have hswap' : inactiveClockIndex (j+1) = activeClockIndex j := by
    cases hp : j.bodd <;> simp [activeClockIndex,inactiveClockIndex,Nat.bodd_succ,hp]
  refine ⟨k,v,hext,hother,?_,?_,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · intro H hH
    obtain ⟨he,huout⟩ := hforce H (fun i => (hH i).mono (hext i))
    have ha : F (H (activeClockIndex j)) m = k :=
      hvalue _ (((hH _).mono (by rw [hact]; exact hva')))
    have hnext : alternatingClock (F (H 0)) (F (H 1)) (j+1) = k := by
      cases hp : j.bodd <;> simpa [alternatingClock,hp,he,activeClockIndex] using ha
    refine ⟨hnext,initialSegment_append_bit huout bit ?_⟩
    have hb := hbit (H 2) (H 3) (by simpa [hv₂] using hH 2) (by simpa [hv₃] using hH 3)
    simpa only [hlen,setReal,clockReal,Set.mem_ofPred_eq,hnext] using hb
  · rw [hswap,hother]
    exact ho'.of_le hs (by omega)
  · refine ⟨na,nc,nd,?_,?_,?_⟩
    · simpa only [hswap',hact] using hua
    · simpa only [hv₂] using huc
    · simpa only [hv₃] using hud

/-- Every finite prescribed suffix is forced on a refinement of the four
original input cylinders. The output remains the actual four-clock real. -/
theorem exists_clock_tail_pattern
    (Q : ℕ → Set (List Bool)) (hd : ∀ i, Dense (Q i)) (ho : ∀ i, Open (Q i))
    (F : Set ℕ → ℕ → ℕ)
    (hs : ∀ H, (∀ i, Meets H (Q i)) → StrictMono (F H))
    (hc : ∀ H, (∀ i, Meets H (Q i)) → ∀ N, ∃ m, ∀ K,
      (∀ i, Meets K (Q i)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (hg : ClockGrowth Q F) (j m : ℕ) (u : List Bool) (w : Fin 4 → List Bool)
    (hi : ClockTailInvariant Q F j m u w) (t : List Bool) :
    ∃ (k : ℕ) (v : Fin 4 → List Bool), (∀ i, w i <+: v i) ∧
      ClockTailInvariant Q F (j+t.length) k (u ++ t) v := by
  induction t using List.reverseRecOn with
  | nil => exact ⟨m,w,fun _ => List.prefix_rfl,by simpa using hi⟩
  | append_singleton t b ih =>
    obtain ⟨k,v,hv,hinv⟩ := ih
    obtain ⟨k',v',hv',_,hinv'⟩ :=
      exists_clock_tail_step Q hd ho F hs hc hg (j+t.length) k (u++t) v hinv b
    refine ⟨k',v',fun i => (hv i).trans (hv' i),?_⟩
    simpa only [List.length_append,List.length_singleton,Nat.add_assoc,List.append_assoc] using hinv'

/-- Equivalent arbitrary-extension interface for the finite-pattern induction. -/
theorem exists_clock_tail_extension
    (Q : ℕ → Set (List Bool)) (hd : ∀ i, Dense (Q i)) (ho : ∀ i, Open (Q i))
    (F : Set ℕ → ℕ → ℕ)
    (hs : ∀ H, (∀ i, Meets H (Q i)) → StrictMono (F H))
    (hc : ∀ H, (∀ i, Meets H (Q i)) → ∀ N, ∃ m, ∀ K,
      (∀ i, Meets K (Q i)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (hg : ClockGrowth Q F) (j m : ℕ) (u : List Bool) (w : Fin 4 → List Bool)
    (hi : ClockTailInvariant Q F j m u w) (target : List Bool) (ht : u <+: target) :
    ∃ (j' k : ℕ) (v : Fin 4 → List Bool), (∀ i, w i <+: v i) ∧
      ClockTailInvariant Q F j' k target v := by
  obtain ⟨t,rfl⟩ := ht
  obtain ⟨k,v,hv,hinv⟩ := exists_clock_tail_pattern Q hd ho F hs hc hg j m u w hi t
  exact ⟨j+t.length,k,v,hv,hinv⟩

end TuringJump.Coding
