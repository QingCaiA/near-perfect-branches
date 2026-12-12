import Branches.Classification

namespace Branches
open Near

private theorem shortData {n d a m k : Nat} (w : Witness n d) (ok : OmegaEq n k)
    (hk : 3 ≤ k) (en : n=2^a*m) (o : ¬ 2 ∣ m) (hi : n/d ≤ 2^a) :
    let A := 2*2^a-1
    ∃ h s t : Nat, 2*(n/d)=2^h ∧ 2^a=n/d*2^s ∧ IsSigma m t ∧
      A+1=2^h*2^s ∧ A*t=2^s*((2^h+1)*m) ∧
      ∀ z, 1 < z → z ∣ m → 2^h ≤ 2*z ∧ A < (2^s+1)*z := by
  have np : ¬ Prime m := by
    intro pm
    have lm : OmegaLE m 1 := ⟨[m],by simp,fun p pp pd =>
      by simp [pp.eq_of_dvd pm pd]⟩
    have := ok.2 _ (cover en lm)
    omega
  obtain ⟨j,hj⟩ := (short_classification w en o hi).resolve_right (fun t => np t.1)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (powCompare (hj ▸ hi : 2^j ≤ 2^a))
  have et : 2^a = (n/d)*2^s := by rw [hj,hs,Nat.pow_add]
  have dp := (witness_ratio w).1
  have ed : d = 2^s*m := by
    apply Nat.mul_left_cancel (show 0 < n/d by omega)
    rw [Nat.mul_comm (n/d) d,Nat.mul_div_cancel' w.2.2.1,← Nat.mul_assoc,← et,← en]
  have hR : 2*(n/d)=2^(j+1) := by rw [hj,Nat.pow_succ']
  obtain ⟨t,st⟩ := sigma_exists (show 0 < m by omega)
  have hh := sigma_mul_power a primeTwo o st
  rw [← en] at hh
  have hg : geom 2 a = 2*2^a-1 := by have := geom_id 2 a (by decide);omega
  have eq := hh.unique w.2.2.2
  rw [hg] at eq
  refine ⟨j+1,s,t,hR,et,st,?_,?_,?_⟩
  · have := Nat.two_pow_pos a
    rw [← hR,Nat.mul_assoc,← et]; omega
  · rw [eq,← hR]
    conv => lhs; rw [en,et,ed]
    grind
  intro z hz dz
  obtain ⟨p,lp⟩ := least_exists (odd_part_nontrivial w en)
  obtain ⟨q,pq,dq⟩ := prime_factor hz
  have pz := Nat.le_trans (lp.2.2 q pq (Nat.dvd_trans dq dz)) (Nat.le_of_dvd (by omega) dq)
  have pn : p ∣ n := by rw [en]; exact Nat.dvd_mul_left_of_dvd lp.2.1 _
  have minp := short_prime w en o hi lp.1 (by intro e; exact o (e ▸ lp.2.1)) pn
  have low := odd_divisor_bound w en o lp.1.1 lp.2.1
  have neq : (2*2^a-1)*(n/d) ≠ (n/d+2^a)*p := fun e =>
    np ((lower_equality w en o lp).mp e ▸ lp.1)
  have lt := Nat.lt_of_le_of_ne low neq
  rw [Nat.mul_comm (2*2^a-1),show n/d+2^a=n/d*(2^s+1) by
      rw [Nat.mul_add,Nat.mul_one,← et,Nat.add_comm],Nat.mul_assoc] at lt
  exact ⟨by omega,Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left lt) (Nat.mul_le_mul_left _ pz)⟩

private theorem oddCancel {h s m t A : Nat} (hr : 8 ≤ 2^h) (ea : A+1=2^h*2^s)
    (eq : A*t=2^s*((2^h+1)*m)) : A ∣ m*(2^h+1) := by
  have d : 2 ∣ 2^h := head_dvd (by cases h <;> simp_all)
  have oa : ¬ 2 ∣ A := by have := Nat.dvd_mul_right_of_dvd d (2^s);omega
  have dt := cancelOdd oa (show 2^s ∣ A*t by rw [eq]; exact Nat.dvd_mul_right _ _)
  obtain ⟨z,ez⟩ := dt
  rw [ez,Nat.mul_left_comm] at eq
  exact ⟨z,(Nat.mul_comm _ _).trans (Nat.mul_left_cancel (Nat.two_pow_pos s) eq).symm⟩

/-- The gcd here concerns the two geometric factors, not n and the index numerator. -/
theorem gcd_control {n d a m k : Nat} (w : Witness n d) (ok : OmegaEq n k)
    (hk : 3 ≤ k) (en : n=2^a*m) (o : ¬2 ∣ m) (lo : 4 ≤ n/d) (hi : n/d ≤ 2^a) :
    let A := 2*2^a-1
    (A.gcd (2*(n/d)+1)=1 ∨ A.gcd (2*(n/d)+1)=3) ∧ A ∣ 3*m := by
  obtain ⟨h,s,t,er,_,_,ea,eq,low⟩ := shortData w ok hk en o hi
  have hr : 8 ≤ 2^h := by omega
  have dA := oddCancel hr ea eq
  have g := smallGcd hr ea dA low
  rw [er]
  refine ⟨g,?_⟩
  obtain ⟨B,K,c,f,r⟩ := Nat.exists_coprime (2*2^a-1) (2^h+1)
  have u := Nat.gcd_pos_of_pos_right (2*2^a-1) (show 0 < 2^h+1 by omega)
  have dB : B ∣ m := by
    apply c.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right u
    rw [← f,Nat.mul_assoc,← r]; exact dA
  rw [f]
  rw [Nat.mul_comm 3 m]
  apply Nat.mul_dvd_mul dB
  rcases g with e|e <;> rw [e] <;> simp

private theorem largeBase {h s m A : Nat} (hr : 64 ≤ 2^h) (st : 2*2^s ≤ 2^h)
    (ea : A+1=2^h*2^s) (d : A ∣ m*(2^h+1))
    (low : ∀ z, 1 < z → z ∣ m → 2^h ≤ 2*z ∧ A < (2^s+1)*z) :
    Prime A ∧ A ∣ m := by
  have ht := Nat.two_pow_pos s
  have ha : 64 ≤ A+1 := by have := Nat.mul_le_mul_left (2^h) ht;omega
  have g := smallGcd (by omega : 8 ≤ 2^h) ea d low
  obtain ⟨B,K,c,f,r⟩ := Nat.exists_coprime A (2^h+1)
  have u := Nat.gcd_pos_of_pos_right A (show 0 < 2^h+1 by omega)
  have dB : B ∣ m := by
    apply c.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right u
    rw [← f,Nat.mul_assoc,← r];exact d
  have hs : (2^s+1)*(2^s+1) ≤ A := by
    by_cases b : 3 ≤ 2^s
    · have e := Nat.mul_le_mul_right (2^s) st
      have v := Nat.mul_le_mul_left (2^s) b
      rw [Nat.mul_assoc] at e
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one];omega
    have v := Nat.mul_le_mul (show 2^s+1 ≤ 3 by omega) (show 2^s+1 ≤ 3 by omega)
    omega
  have big : ∀ z, 1 < z → z ∣ m → 2^s+1 < z := by
    intro z l dz
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hs (low z l dz).2)
  have lb : 2 ≤ B ∧ B ≤ A := by
    rcases g with e|e <;> rw [e] at f <;> omega
  obtain ⟨p,pp,dp⟩ := prime_factor lb.1
  have dm := Nat.dvd_trans dp dB
  obtain ⟨z,hz⟩ := dp
  have ez : z=1 := by
    by_cases b : 1 < z
    · have dz : z ∣ m := Nat.dvd_trans (by rw [hz];exact Nat.dvd_mul_left _ _) dB
      have v := Nat.mul_le_mul_left p (Nat.le_of_lt (big z b dz))
      rw [Nat.mul_comm p (2^s+1),← hz] at v
      have := (low _ pp.1 dm).2
      omega
    by_cases e : z=0
    · rw [e,Nat.mul_zero] at hz; omega
    omega
  rw [ez,Nat.mul_one] at hz
  have p32 := (low _ pp.1 dm).1
  have op : ¬ 2 ∣ p := fun h => by have := primeTwo.eq_of_dvd pp h;omega
  have ep := oneBase g pp op (by omega) ha (N := h+s) (by rw [Nat.pow_add,ea])
    (i := 1) (by rw [Nat.pow_one,← hz,Nat.mul_comm];exact f)
  rw [ep];exact ⟨pp,dm⟩

/-- A Mersenne prime with positive even exact exponent is forced
below the quadratic boundary. The odd prime count is unrestricted. -/
theorem even_mersenne {n d a m k : Nat} (w : Witness n d) (ok : OmegaEq n k)
    (hk : 3 ≤ k) (en : n=2^a*m) (o : ¬2 ∣ m) (lo : 32 ≤ n/d) (hi : n/d ≤ 2^a)
    (quad : 2^a < 2*(n/d)^2) :
    let A := 2*2^a-1
    Prime A ∧ A^2 ∣ m ∧ ∃ e u, 2 ≤ e ∧ 2 ∣ e ∧ m=A^e*u ∧ ¬ A ∣ u := by
  obtain ⟨h,s,t,er,et,sg,ea,eq,low⟩ := shortData w ok hk en o hi
  have hr : 64 ≤ 2^h := by omega
  have sh : 2*2^s ≤ 2^h := by
    have v : 2^s < 2^h := by
      apply Nat.lt_of_mul_lt_mul_left (a := n/d)
      rw [← et,← er,Nat.mul_left_comm (n/d) 2,← Nat.pow_two]
      exact quad
    have le : s+1 ≤ h := by
      by_cases he : h ≤ s
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) he;omega
      omega
    rw [← Nat.pow_succ'];exact Nat.pow_le_pow_right (by decide) le
  let A := 2*2^a-1
  obtain ⟨pa,da⟩ := largeBase hr sh ea (oddCancel (by omega : 8 ≤ 2^h) ea eq) low
  obtain ⟨e,u,em,pu,nu⟩ := extract_power pa (show 0 < m by omega)
  have he : 0 < e := by
    by_cases v : e=0
    · rw [v,Nat.pow_zero,Nat.one_mul] at em
      exact False.elim (nu (em ▸ da))
    omega
  have dh : 2 ∣ 2^h := head_dvd (by cases h <;> simp at hr ⊢)
  have oa : ¬2 ∣ A := by
    have := Nat.dvd_mul_right_of_dvd dh (2^s)
    unfold A;omega
  obtain ⟨r,sr⟩ := sigma_exists pu
  have su := sigma_mul_power e pa nu sr
  rw [← em] at su
  have g : ¬ 2 ∣ geom A e := by
    intro v
    obtain ⟨j,eg⟩ := splitEven oa v
    have dt : 2^s*2 ∣ t := by
      rw [sg.unique su]
      change 2^s*2 ∣ geom A e*r
      rw [eg,show A+1=2^h*2^s from ea,Nat.mul_comm (2^h)]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
        (Nat.mul_dvd_mul (Nat.dvd_refl _) dh) _) _
    have dz := Nat.dvd_mul_left_of_dvd dt A
    change A*t=2^s*((2^h+1)*m) at eq
    rw [eq] at dz
    rcases primeTwo.2 _ _ (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos s) dz) with d|d
    · omega
    exact o d
  have ev : 2 ∣ e := by have := parity oa e;omega
  have b : 2 ≤ e := by omega
  exact ⟨pa,Nat.dvd_trans (Nat.pow_dvd_pow A b) (show A^e ∣ m by
    rw [em]; exact Nat.dvd_mul_right _ _),e,u,b,ev,em,nu⟩

theorem squarefree_bound {n d a m k : Nat} (w : Witness n d) (ok : OmegaEq n k)
    (hk : 3 ≤ k) (en : n=2^a*m) (o : ¬2 ∣ m) (hi : n/d ≤ 2^a)
    (quad : 2^a < 2*(n/d)^2) (sf : ∀ p, Prime p → ¬ p^2 ∣ m) : n ≤ cap k 31 := by
  by_cases e : 32 ≤ n/d
  · have r := even_mersenne w ok hk en o e hi quad
    exact False.elim (sf _ r.1 r.2.1)
  exact quotient_bound k 31 w ok.1 (by omega)

end Branches
