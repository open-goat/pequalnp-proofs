import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132941__k13
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def q8e (vs:LN) (w vi vj:Nat) (ng:B) (r:Nat):Nat:=let q:=q8 vs w r;Nat.lor q (if q.testBit vi^^ng then Nat.pow 2 vj else 0)
def r3e (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w vi vj:Nat) (ng fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&Nat.blt vj 6&& !(vs.contains vj)&& !(m6 w vj)&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8e vs w vi vj ng r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSliceEq {u R T E R' E' G d L vs w vi vj ng fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3e u R T R' G d vs w vi vj ng fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3e,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,w6⟩,vj6⟩,vjn⟩,wjv⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr vjn;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r0e:∀ r,q8e vs w vi vj ng r<64:=fun r=>by unfold q8e;change Nat.lor _ _<2^6;exact Nat.or_lt_two_pow (r0 vs w r w6 fun v hv=>R6 v (hvs v hv).1) (by split;exact Nat.pow_lt_pow_right (by decide) vj6;decide)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8e vs w vi vj ng r.val,r0e r.val⟩
 have hne:∀ r i,i≠vj->(q8e vs w vi vj ng r).testBit i=(q8 vs w r).testBit i:=fun r i hi=>by unfold q8e;rw [n3,q9,decide_eq_false hi,baf,bof]
 have hvjn:vj ∉ vs:=decide_eq_false_iff_not.mp vjn
 have heq:∀ r,(q8e vs w vi vj ng r).testBit vj=((q8 vs w r).testBit vi^^ng):=fun r=>by unfold q8e;rw [n3,r1 vs w r vj hvjn,wjv,bfo,q9,decide_eq_true rfl,bat]
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases ivj:i=vj
  · subst ivj
    by_cases ivi:vi ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp ivi;obtain ⟨j6,jR⟩:=hR' j hj
      have hb:∀ r:a4,c1 (f r) (m4 (m9 i))=(c1 r (m4 (m9 j))^^ng):=fun r=>by rw [n1,n1,o5 ⟨i,i6⟩ (f r),o5 ⟨j,j6⟩ r];exact (heq r.val).trans (by rw [r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2])
      cases ng
      · rw [show q3 f (h8 (m4 (m9 i)))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;simpa only [Bool.xor_false] using hb r];exact .inl (m3m (m3m jR))
      · rw [show q3 f (h8 (m4 (m9 i)))=f6 (h8 (m4 (m9 j))) from funext fun r=>by change c1 (f r) _ = !(c1 r _);simpa only [Bool.xor_true] using hb r];exact h1 (.inl (m3m (m3m jR)))
    · exact .inr (.inl ⟨w.testBit vi^^ng,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),heq r.val,r1 vs w r.val vi ivi]⟩)
  · by_cases iv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
      rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r,hne r.val vs[j] ivj];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
      exact .inl (m3m (m3m jR))
    · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),hne r.val i ivj];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
  let gz:=cz||u1 d P mz
  let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
  if (u|| !gz)&& !(ca||u1 d P ma) then false else
  let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
  if (v|| !gz)&& !(cb||u1 d P mb) then false else
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if gz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 obtain ⟨hka',h⟩:=hk (u|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 obtain ⟨hkb',h⟩:=hk (v|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 have hka:u=true->(u3 d a||u1 d P (Nat.land a d))=true:=fun hu=>hka' (by rw [hu];rfl)
 have hkb:v=true->(u3 d b||u1 d P (Nat.land b d))=true:=fun hv=>hkb' (by rw [hv];rfl)
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,bl] at h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=hka' (by rw [hz];simp only [bnf,Bool.or_true])
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=hkb' (by rw [hz];simp only [bnf,Bool.or_true])
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,n0,_,nx):=c
 match aa82 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (_ :TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0nx q1 at h;dsimp only at h
 cases hn1:aa82 (toC256 nx) (Nat.sub hi t.cuts.length) with
 | none=>rw [hn1] at h;cases h
 | some sn=>
  rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
  have ha:=ae.mp h0;rw [<-p2]
  exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
     · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC256 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+1024,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→Nat→List Nat→BS→List (List Nat)
 | 0,_,_,_=>[]
 | n+1,pm,pn,st=>
  let s:=rf st
  let (rm,s1):=if s.1%2=0 then (pm,adv s 1) else ((s.1>>>1)&&&((1<<<nw)-1),adv s (nw+1))
  let s1:=rf s1;let kp:=mW pn s1.1;let s2:=rf (adv s1 pn.length)
  let (nn,s3):=if s2.1%2=0 then (1,adv s2 1) else if (s2.1>>>1)%2=0 then (2,adv s2 2) else if (s2.1>>>2)%2=0 then (0,adv s2 3) else ((s2.1>>>3)&&&15,adv s2 7)
  let p:=rSt ws w nn s3 kp
  gW (mW rs rm) (gW p.1 [])::rSs rs ws w nw n rm p.1 p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n 0 [] (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
def uCg:Nat->Nat->List (Nat×Nat×Nat)×Nat
 | 0,w=>([],w)
 | n+1,w=>let (gs,w'):=uCg n (w>>>12);((w&&&3,(w>>>2)&&&31,(w>>>7)&&&31)::gs,w')
def uCc:Nat->Nat->List (Nat×List (Nat×Nat×Nat))
 | 0,_=>[]
 | n+1,w=>let (gs,w'):=uCg ((w>>>8)&&&7) (w>>>11);(w&&&255,gs)::uCc n w'
def uC (ws:List Nat):List (Nat×List (Nat×Nat×Nat)):=ws.flatMap fun w=>uCc (w&&&255) (w>>>8)
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0xff000000ff0000000000f0f00000f0f000ff000000ff0000fffff0f0fffff0f0ffffff00ffffff00aa00aa00aa00aa008888888888888888fffffffff0f0f0f0,0xff00f000ff00f0ffccffccffccffcc00cc00cc00cc00ccffff0f00ffff0f0000f000f000f000f00f000f000f000f00fff0fff0fff0fff00000ff000000ff00,0xfff0f000fff0f0f0ff0000f0ff00007700770077007700f000f000f000f000f0f00000f0f000000f0f00000f0f00000f0f0f0f00000000ffff00f0ffff00f0,0xfcfcfcfcfcfcfcfcf0fff0f0f0fff0f044cc44cc44cc44ccff00f000ff00f0000ff00ff00ff00ff03300330033003300ff0f0000ff0f0000cc00cc00cc00cc00,0xf0f0f000f0f0f000c0c0c0c0c0c0c0cff33ff33f030f0308800880088008800aaa0aaa0aaa0aaa0ff00fff0ff00fff0ff000f00ff000f0000ffff0000ffff00,0xaa22aa22aa22aa22fff00000fff000000f00ff000f00ff000000fff00000fff0fff0ff00fff0ff00fffffff0fffffff0ffffccccffffcccc3030303030303030,0xfff0f0f0fff0f0f000fc00fc00fc00fc8888f8f88888f8f83333000033330000ffffffff00f000f00f0fff000f0fff00aaaaaa00aaaaaa0000000000ffffff00,0xfffff000fffff00000ff00cc00ff00ccc0c0c0c0c0c0c0c0f0f0f000f0f0f000ffffff0000000000aa00aaaaaa00aaaaff0fff00ff0fff000f0ff0f00f0ff0f0,0xf0f000f0f0f000f0a8a8a8a8a8a8a8a8ffffff00f0f0f00000f0f0f000f0f0f0aa00faf0aa00faf0ffffaa00ffffaa00cccc0000cccc0000fffffff0f0f0f0f0,0x55ff000055ff00000000cccc0000cccc7777770077777700f000f0f0f000f0f0ff33ff00ff33ff0088aa88aa88aa88aaaa88aa88aa88aa8888ff88ff80f080f0,0xcfcccfcccfcccfccffff0ff0ffff0ff0ffff3300ffff3300fc00fc00fc00fc00ccccc0c0ccccc0c0ff00ffccff00ffcc000f0000000f0000ffff0f0ff0f00000,0x88f888f888f888f8ff30ff30ff30ff30ffff8888ffff88883333303033333030ff00cc00ff00cc00f0fcf0fcf0fcf0fcffffffff0000f0f0bb33bb33b030b030,0xf0000000f00ff0fff0f00000000fffffffff0f000007777000077770000f0f0fff0f0f0fff00fff00000fff0000ffc0ffc0ffc0ffc00000ffcc0000ffcc,0xfaf0faf0faf0faf0ccffccffc0f0c0f0000000f0000000f0ccccccc0ccccccc0aaf0aaf0aaf0aaf03333330033333300ffff0f0f00000000aa00aa0aaa00aa0a,0x33cc33cc33cc33cceeeeeeeeeeeeeeee77cc77cc77cc77ccfff000f0fff000f0c0ccc0ccc0ccc0cc00fffff000fffff000000000ffff0f000f0c0f0c0f0c0f0c,0xf0c0f0c0f0c0f0c0aa000a00aa000a00ccccffccccccffccf00f0000f00f0000333333303333333088ff888888ff8888cccccc00cccccc00ccfcccfcccfcccfc,0xaaaa8888aaaa888888ff000088ff0000f0fff000f0fff000cc00ff00cc00ff00ff003300ff003300ccff0000ccff0000cccc00cccccc00cc55ff550055ff5500,0xffaaffaaffaaffaaaa0aaa0aaa0aaa0afffffffff000f000aa00aaa0aa00aaa0ccccfcfcccccfcfcffccf0c0ffccf0c0ffcc0000ffcc0000ff0cff0cff0cff0c,0xccffccccccffcccc55ff44cc55ff44cc0000fcfc0000fcfc88f088f088f088f07777070077770700f0ff00f0f0ff00f0777077707770777088ff88ff00000000,0xfcfcf0f0fcfcf0f000aa00aa00aa00aafcf0fcf0fcf0fcf0cf00cf00cf00cf00ffccff00ffccff00f3f0f3f0f3f0f3f03330333033303330ffff00ccffff00cc,0xf000ff00f000ff00aaaa0a0aaaaa0a0a0fff0fff000000000f0f0c0c0f0f0c0cffff7700ffff7700aaaaaaa0aaaaaaa02222222222222222ffff3030ffff3030,0xffffcc00ffffcc00f8f8f8f8f8f8f8f8ffff0c0cffff0c0c0000f0000000f000f0f0f000ffffff0000ccffcc00ccffcc55005500550055008888aaaa8888aaaa,0xaaaa0a00aaaa0a003f003f003f003f00bb33aa00bb33aa00ba30ba30ba30ba30ffff0f0000000000ffffffff770077008800f8008800f800ffccffc0ffccffc0,0xf0fffff00000000cccc0c0ccccc0c0cff330000ff330000ffcc00ccffcc00ccccc0ccc0ccc0ccc0fcfc0000fcfc000054fc54fc54fc54fcf0ccf0ccf0ccf0cc,0xcccc00c0cccc00c0c0f0c0f0c0f0c0f03300ff003300ff00ffffaaaaffffaaaa44444444444444440f0000000f000000aa000a0aaa000a0af0f0c0c0f0f0c0c0,0xff003000ff00303333030033330300888888008888880000ff00fc00ff00fc8800f8f08800f8f0f300f300f300f300ffccccccffcccccc5555000055550000,0xffff0f00f0f0000088ff880088ff8800fcccfcccfcccfccccc0ccc0ccc0ccc0cccffcc00ccffcc00ffffffccffffffccffffc0c0ffffc0c0444c444c444c444c,0xfcfcfc00fcfcfc0000ee00ee00ee00eeff88ff88ff88ff88fff00f00fff00f00f0f0f0f0fffffff000cccccc00cccccc000fff00000fff00ff008800ff008800,0x3f330f003f330f0000ccf0fc00ccf0fcf0fc00ccf0fc00ccfcfc00fcfcfc00fcf3f3f0f0f3f3f0f055ff050055ff05003333333030303030ccccccc0c0c0c0c0,0x8888a8a88888a8a888888a8a88888a8aff00fc00ff00fc00888808088888080877ff770077ff77000000aaaa0000aaaaf030f030f030f0300f00fff00f00fff0,0x707070707070707033ff000033ff000000ff008800ff0088888888aa888888aa33ff330033ff330000fcfcfc00fcfcfc5700570057005700aaffaa00aaffaa00,0x33ff30f033ff30f0f5fff0f0f5fff0f00f0f0a000f0f0a00ff0f0f00ff0f0f00ff33ff30ff33ff308800ff008800ff00ff33f030ff33f0300000f8f80000f8f8,0xaaaaaaa0a0a0a0a07f0f00007f0f00008a8a8a8a8a8a8a8aff00aa00ff00aa00fff0ccc0fff0ccc00ccc0ccc0ccc0ccc00000c0c00000c0c3333cccc3333cccc,0xaa00aa22aa00aa22fffffaf0fffffaf00fff0fff00f000f000fff00000fff000ccffc0f0ccffc0f0ffcc0f0cffcc0f0c0000faf00000faf080f080f080f080f0,0x50f050f050f050f000f0000000f0000000f800f800f800f8fffffcfcfffffcfcaaaa0a0aa0a00000aaa0aa00aaa0aa0000f0fff000f0fff00f000f0c0f000f0c,0xfcfcccccfcfccccccc00fcf0cc00fcf0cfc0cfc0cfc0cfc0a0a0a0a0a0a0a0a000fc00f000fc00f0ccf0ccf0ccf0ccf0aa02aa02aa02aa0230ff303030ff3030,0xaa22aa00aa22aa00ff000c00ff000c000f0f0f0c0f0f0f0cf0f0f0c0f0f0f0c0ffffccccf0f0c0c0ffff0f0cffff0f0c88ff88f888ff88f8f800f800f800f800,0xccfc00f0ccfc00f0cccc0c00cccc0c00aa20aa20aa20aa20ffff00fcffff00fcff00f0f0ff00f0f00fff0f000fff0f0000cc00fc00cc00fc8888aa888888aa88,0xff33ff3300300030f8fff8fff0f0f0f0ffff80f0ffff80f0ff00ffaaff00ffaa3c3c3c3c3c3c3c3c30f030f030f030f00fcc0fcc0fcc0fcccc00cccccc00cccc,0xff33ff00f030f000ff003000ff003000f0f0a000f0f0a000f7f0f7f0f7f0f7f03333003033330030cc00fc00cc00fc00aaaaa8a8aaaaa8a888f8f8f888f8f8f8,0xf0ffc0ccf0ffc0cccfcf0000cfcf0000fc00fcfcfc00fcfcffffffff00fc00fc00000000ffffaa00ff77ff00ff77ff000f030f000f030f00ff0000f0ff0000f0,0xee00ee00ee00ee00fffcfffcfffcfffcf0f03030f0f03030f0f0fcfcf0f0fcfc5500770055007700f3f30000f3f30000ccc0fff0ccc0fff0c0c0f0f0c0c0f0f0,0x88cc88cc80c080c000ff003300ff00308833883380308030aaaa0000aaaa0000ff005500ff00550088a888a888a888a80000ffaa0000ffaaaa00ff00aa00ff00,0xaaffaaf0aaffaaf0ff0fff0ff000f000ff0ff000ff0ff000fffff0c0fffff0c0ff0fff000000000077077700770777008080f0f08080f0f00033003000330030,0xfc000000fcf0000000f0000000aaaaaa00a0a0a00000000000fffffff0f030f000f030f000f0f0c0c0ffffccccaa008800aa008800ff000300ff000300,0xc000c000c000c3f0f3f0f33003300ff030000ff0300003f303f303f303f30fff0ffc0fff0ffc00000ff300000ff30ffffff30ffffff30ff00fffcff00fffc,0xf00f0000f00f000bbaabbaabbaabbaa33223322332233220a0a0a0a0a0a0a0a03000300030003000c000c000c000c00000000cc000000cc0c0ccccc0c0ccccc,0xffff0700ffff07000000ff880000ff88770f0000770f0000ffff88f0ffff88f05500f5005f00ff00ffff0000f0f00000cc33cc33c030c030550055005f005f00,0xaa00aaf0aa00aaf00fff00f00fff00f0ffffc0f0ffffc0f00f0cffcc0f0cffccffffaa00f0f0a000ccffccfcccffccfc00000000ff0fff008800888888008888,0x444444cc444444ccaa0aaa00aa0aaa0000ff0ff000ff0ff033003f0033003f00f00ff000f00ff000fffffffff0fcf0fc0c0cff0c0c0cff0cff0c0c0cff0c0c0c,0xfcffccccfcffcccc00000000ff33ff00ff303030ff303030a000f0f0a000f0f0880888088808880800000000ffff8888ffff7070ffff7070f8f80000f8f80000,0xf0fc0000f0fc8a008a008a008a00ff03ff0300000000a800a800a800a800c0ffc0c0c0ffc0c000ff00c000ff00c00000ffc00000ffc0ffffffc0ffffffc0,0x8a888a888a888a88ff33ff00000000000f00cfcc0f00cfccf0fff0fcf0fff0fc000f000c000f000ccfcc0f00cfcc0f003330fff03330fff03030f0f03030f0f0,0xf0f03000f0f0300cfcfcf00cfcfcf00ff55ff00ff55ff0000ff00aa00ff00aaffff5500ffff550000ffffcc00ffffcc5050505050505050a8aaa8aaa8aaa8aa,0x88ff80f088ff80f088aa888888aa888822aa22aa22aa22aaaaaa00aaaaaa00aa000f00f0000f00f04454445444544454aaaaffaaaaaaffaa3333ff003333ff00,0x888888f8888888f8ffff8888f0f08080003330300033303000ccc0c000ccc0c000cc00000fcf0000ffffff33fffff0300000ff330000f030ff330000f0300000,0xf00cf00cf00cf00c3f3f3f3f30303030bb33ba30bb33ba30ffffcfccffffcfcc55ff55f055ff55f03300f3f03300f3f000cc00c000cc00c07770770077707700,0x77000000770077000000770000008f8f00008f8f0000ff70ff70ff70ff7000ff000f00f00000a8a88888a8a88888fffffff000000000fff3fff0f0f0f0f0,0xffffcf00ffffcf00fffcff00fffcff00fffffc00fffffc00000050f0000050f055ff50f055ff50f0faf00000faf000008880888088808880f0f08080f0f08080,0xfcf0cc00fcf0cc0000cf000000cf0000ff300000ff30000000000000ffff0c0c00ff000c00ff000c00fc000000fc0000fcfc0c0cfcfc0c0cfaf0aa00faf0aa00,0x8800aa008800aa0000c000f000c000f0fff03330fff03330f000f0c0f000f0c0fcccf000fcccf0000f0c0f000f0c0f00fc00f000fc00f000fffcfff0fffcfff0,0xf0f00000f0f0000fc00cc00fc00ccf0ff0f00f0ff0f00fcff0c00fcff0c00f3ff0300f3ff0300ccfc0000ccfc0000aaa0aaaaaaa0aaaa000ffff0000ffff0,0x3333222233332222ddccddccddccddcc0000eeee0000eeeee0e0e0e0e0e0e0e0fafafafafafafafab0b0b0b0b0b0b0b03f3f00003f3f0000f0fffff0f0fffff0,0xff44ff44ff44ff445555550055555500aaaaeeeeaaaaeeee00ffcccc00ffcccc00330000003300005555444455554444ddddccccddddcccc0f0f0a0a0f0f0a0a,0xf8fff0f0f8fff0f00000ff000f00ff00ffff00aaffff00aa3f3f3f003f3f3f0033f033f033f033f0aafaaafaaafaaafaee0eee0eee0eee0e0000330000003300,0x77ff070077ff0700ffff8f00ffff8f00fffff800fffff800555555005f5f5f0088cc88c088cc88c0aafffaf0aafffaf088fff8f888fff8f87733773370307030,0xf0f0ff00f0f0ff0008800f8008800f8000000000f0fff000f0fff0000000000770077707700777077777770777777707f0f77007f0f770080f0f0f080f0f0f0,0x3f333f3330303030ff33ff33f030000000ccf0cc00ccf0ccffcc0f00ffcc0f000c00ff000c00ff00575757005757570044ccf4fc44ccf4fc44fc44fc44fc44fc,0x70007000700070000000707000007070f8ff0000f8ff0000ff0000ccff0000cc0c0f0c0c0c0f0c0caa888888aa888888ff000c0cff000c0c00fffcfc00fffcfc,0x3f0f33003f0f3300f3f03300f3f033000000f3f00000f3f0ffff50f0ffff50f0ffffff88ffffff88f0f0ff00f0f0ff00f8f88888f8f888880700070007000700,0xff00c000ff00c000ffc00000ffc00000003f0000003f0000af0faa00af0faa00f333f000f333f000ffc0fff0ffc0fff0ff0fff0cff0fff0cff0fcc0cff0fcc0c,0xf3fff0f0f3fff0f0ffff30f0ffff30f00000fcf00000fcf0fffff300fffff3000000ff0c0000ff0c0c0cfcfc0c0cfcfcffc0c0c0ffc0c0c0cfcfc0c0cfcfc0c0,0xa888a888a888a888fff3fff0fff3fff0fff0fffcfff0fffcf000f030f000f03000f000c000f000c0f3f0fff0f3f0fff03330330033303300cc00ccc0cc00ccc0,0xaaa2aaa2aaa2aaa2aaa8aaa8aaa8aaa8cccf0000cccf0000ffff3330ffff3330fffc0000fffc0000555f0000555f0000ffffaaa0ffffaaa0fccc0000fccc0000,0xff0f0000ff0f00fcff0000fcff0000ffff0300ffff03000c00cccc0c00ccccf3ff0000f3ff0000ffff0c00ffff0c00ff00ff0cff00ff0c888a888a888a888a,0xccccff00ccccff00ccccf0f0ccccf0f0c0f0c0c0c0f0c0c00c0c0f0c0c0c0f0cf0303030f0303030f0fcfcfcf0fcfcfccc00cf00cc00cf00ff00f300ff00f300,0xfcfcfcccfcfcfccc00fa00fa00fa00faffa0ffa0ffa0ffa054545454545454543232323232323232c8c8c8c8c8c8c8c84c4c4c4c4c4c4c4cecececececececec,0xff00ee00ff00ee0033ff000033ff00cc330000cc330000ffff33ccffff33ccffcceeccffcceecca8fca8fca8fca8fcccaaccaaccaaccaaffaacc88ffaacc88,0x5544554455445544ffaa0000ffaa0000ffeeffeeffeeffeeffaaaaaaffaaaaaaeeeeaaaaeeeeaaaa5555554455555544f5f0f5f0f5f0f5f0ffff4444ffff4444,0x3300f3003300f30088aa08aa88aa08aa003c003c003c003c0030003000300030fc0cfc0cfc0cfc0c0330033003300330cffccffccffccffc4f444f444f444f44,0xff333f3ff030303000ccf0f00fcff0f0ff008800ff00800088fff8f088fff8f0773377307f307f30aaaaa0a0aaaaa0a00000aa000000aa00000000aa000000aa,0x88ff888880f0808000ff70f000ff70f0770000007f0f0000ffff88ffffff80f0003300330030003088f0f8f088f0f8f0ff000f00ff0f0f0088ccc8c088ccc8c0,0xaa222a2aaa222a2a44ccc4c444ccc4c400ff00f000f000f044cc00004fcf0000ffffbb33ffffb030bb33bb33b03000008888f8f08888f8f08800080888000808,0x880088f0880088f088f0880088f08800ffffffff77cc77ccf8f8f800f8f8f8000000ff000f0fff00ff33ff03f030f000aa888a8aaa888a8a88aaa8a888aaa8a8,0xffffffff777077708800888088008880fffffffff0ccf0ccffcc00c0ffcc00c000000000ff77ff007700f7f07700f7f08fff00008fff000088ff88f088ff88f0,0x55ff050f50f0000055ff00f055ff00f0f0f0f0f0fffffaf0ffffaaf0ffffaaf00000000088ff8888ff330030ff33003088f8888888f88888888f8888888f8888,0xf00ff00cf00ff00c3f30fff03f30fff0f0fff0c0f0fff0c000ffffc000ffffc0ffc0f0c0ffc0f0c044cc54fc44cc54fc3333323033333230ffff0030ffff0030,0x7700750077007500aaf0aafaaaf0aafaaaffaaa0aaffaaa03333033033330330cccc0cc0cccc0cc0f33f0000f33f0000ff000f0cff000f0cff00f0c0ff00f0c0,0x70700000707000008f008f008f008f00ffff0070ffff0070ffff7000ffff700000ff00f800ff00f80c0f0f0c0c0f0f0ccc000c0ccc000c0cccfffcfcccfffcfc,0xaf0f0000af0f0000050f0000050f000088ff8888000000008888080088880800000088f8000088f8f7f7f0f0f7f7f0f0f7f0f0f0f7f0f0f0ff880000ff880000,0xffcfccccffcfccccffffccfcffffccfc33f300f033f300f000f300f000f300f00fff0ccc0fff0cccf0c0ffccf0c0ffcc3030ff303030ff30ffcfff00ffcfff00,0xfcfc00f0fcfc00f00cfc0cfc0cfc0cfca8ffa8a8a8ffa8a83f3030303f3030303f3f30303f3f3030c0cfc0c0c0cfc0c0f0ffc0c0f0ffc0c0ffccfcccffccfccc,0xffffcc000f0f0c000f0f0c00fffffcf0fffffcf0f0ff3030f0ff303030ff000030ff0000fffffffff300f30003ff000003ff00000300ff000300ff00,0xf0c00000f0c0f00ffcc0f00ffccffccf0ccffccf0ccfffcf0f0fffcf0f0cf0fcc00cf0fcc00ccffccf0ccffccf0cc00ccf0cc00ccf033ff00f033ff00f0,0xf0c0f000f0c0f000ff30fff0ff30fff0ccff00f0ccff00f0fcfff0f0fcfff0f0fffff3f0fffff3f0ff330f00ff330f00f0ff00ccf0ff00ccfffff030fffff030,0x770055007700550000f0003000f0003000f030f000f030f00f003f000f003f00cccc0f00cccc0f0033330f0033330f00cccc00f0cccc00f0003000f0003000f0,0xffffccc0ffffccc00000fffc0000fffc0ff000f00ff000f00ff000000ff00000c00cc00cc00cc00c0cc00cc00cc00cc030f000f030f000f0f030f000ff33ff00,0x3f3300003f3300000000cfcc0000cfcccfcc0000cfcc0000ffc0ffccffc0ffcc00cf00cc00cf00cc8888aa8a8888aa8afff30000fff30000333f0000333f0000,0xccc0cc00ccc0cc00fc00cc00fc00cc00cccc0ccccccc0cccccccfcccccccfccc8888a8aa8888a8aa5500f5005500f5004444c4cc4444c4ccffffc0ccffffc0cc,0x330033303300333000cc000c00cc000cffccfffcffccfffccc00cc0ccc00cc0cff000f00f00000000c0cc0c00c0cc0c0000c00cc000c00ccfffcffccfffcffcc,0xf0f0f000f0f0f0000000000f0c0c0c0f0c0c0c03033303030333030c0ccc0c0c0ccc0c03330303033303030ccc0c0c0ccc0c0c0cc0ccc00cc0ccc00,0x30f0303030f030300fff0f0f00000000fcfcf0fcfcfcf0fcfcfcfcf0fcfcfcf0cc0000cccc0000cc0033330000333300ccffffccccffffcc00cccc0000cccc00,0xfff0f3f0fff0f3f0fff0fcf0fff0fcf03333f0f03333f0f00cff0c0c0cff0c0cf3f3f300f3f3f300ffff3f00ffff3f00cfcfcccccfcfccccfcf0fcfcfcf0fcfc,0x2a2a2a2a2a2a2a2aeaeaeaeaeaeaeaeaf4f4f4f4f4f4f4f4d0d0d0d0d0d0d0d0f2f2f2f2f2f2f2f20000cc000000cc000000c0cc0000c0ccfcf0fff0fcf0fff0,0xeeeeee00eeeeeeff00ffeeff00ffeeff00ee00ff00ee00ffff1100ffff1100f0fef0fef0fef0fe0033ffcc0033ffcc54545444545454440e0e0e0e0e0e0e0e,0x333333223333332244ff444444ff4444ff444444ff44444400ff004400ff0044ffffbb00ffffbb00ee00eeeeee00eeeeeeee00eeeeee00eeeeeeee00eeeeee00,0xffddffccffddffccccffcceeccffcceeccff88aaccff88aa0033002200330022ffccaa88ffccaa88fcfca8a8fcfca8a8aaff88ccaaff88ccaaccaaccaaccaacc,0xf0f03000f0f030005555110055551100aaaaff00aaaaff00aaaaccccaaaacccc7755330077553300aa88ffccaa88ffcceeccffcceeccffcc3311330033113300,0xbb00bb00bb00bb00ffffeeeeffffeeeeeeee0000eeee0000110011001100110000bb00aa00bb00aa00aa00ee00aa00eeff55ff44ff55ff4400ee00aa00ee00aa,0xcf0ccf0ccf0ccf0caaffaaaaaaffaaaabbbbaaaabbbbaaaaaaeeaaeeaaeeaaeeeeaaeeaaeeaaeeaaaaff0000aaff00000000550000005500ffffffaaffffffaa,0xf0a0f0a0f0a0f0a0ff50ff50ff50ff5044f444f444f444f4bbb0bbb0bbb0bbb0f444f444f444f444e0eee0eee0eee0eeeee0eee0eee0eee00eee0eee0eee0eee,0xff220000ff220000a0aaa0aaa0aaa0aacc44cc44cc44cc44ffffa0a0ffffa0a05f005f005f005f00ff000f0aff000f0aaa8aaa8aaa8aaa8aa0f0a0f0a0f0a0f0,0x5500ff005500ff00dddd0000dddd0000ffff2222ffff2222dd00dd00dd00dd00ff22ff22ff22ff2200aaffaa00aaffaa22ff222222ff22220000ff220000ff22,0x8030f0f08030f0f0f7fcf0f0f7fcf0f0bb333b3bb0303030aafffaf0a0f0f0f088fff8f880f0f0f0ffccf0c0ffcff0c05f5f00005f5f000000aaaaaa00aaaaaa,0xbb330b03b030000088ff88f880f080f0ff33ff3377307730f7f0f0f0fffff0f0ffffff00fff0ff0088ff880080f0800088338830883388300f0f0f0f070c070c,0xff707000ff7070ffcc7040ffcc70408f8fff008f8fff0088cc08cc80cc00ccccfffcfcc0f0f0f088ff8aff80f080f0555505005f5f0f00bb33ab03b030a000,0x88ff770088ff7700cccc80c0cccc80c00000000088ff8800770f7700770f7700000077cc000077cc77cc000077cc0000070c070c070c070c70c070c070c070c0,0x888088f0888088f08f0fff008f0fff00ff77ff00f070f00080fff0f080fff0f00f0f7f000f0f7f00000088ff000080f088ff000080f0000088ff080088ff0800,0xbb330b00bb330b00888888f0888888f0777777007070700088888800808080008800f8f88800f8f8880088f8880088f888f8880088f8880088f0888088f08880,0x8800c8f08800c8f055ff553055ff5530aa00aafcaa00aafc0f0f5af00f0f5af000fffaf000fffaf0050fff00050fff00ff33ff33ff30ff3044ff44fc44ff44fc,0x55ff44fc55ff44fc3333223033332230aaf3aaf0aaf3aaf0bb33aa00b030a000bbf3aaf0bbf3aaf0f0f0f0f0fbf3faf0550f550c550f550c550f440c550f440c,0xaa000a00a0000000aa33aa30aa33aa30223322302233223054ff44cc54ff44ccbb33ab00bb33ab0055ff45cc55ff45cc55cf44cc55cf44ccbb33aa30bb33aa30,0xcfff3000cfff3000cfff0000cfff0000ffff3000ffff30ffffff0300fc0000ff0300fcff0300fca8ffa800a8ffa8005757070057570700003fffc0003fffc0,0x5577050055770500ccffcc00c0f0c000cc33cc30cc33cc300f0f0f0f030c030cc030f0f0c030f0f0f3fcf0f0f3fcf0f000fffcf000fffcf075ff750075ff7500,0xaaf088f0aaf088f0aaff88ffa0f080f00f030f0c0f030f0c0f3c0ff00f3c0ff00ffc0ff00ffc0ff000fff3f000fff3f0ff330f03f030000055ccf5cc55ccf5cc,0xffff0cc0ffff0cc0b8f0aaf0b8f0aaf0aa22aa00a020a0000fc30ff00fc30ff00ff00f3c0ff00f3cf00ff03cf00ff03caaf0b8f0aaf0b8f055ff770055ff7700,0x555f5500555f5500aaafaaa0aaafaaa0bbb3bbb3b0b0b0b000000000ffff0ff0ffff0ff000000000aaaa0aa0aaaa0aa0fccf0000fccf0000ffff0330ffff0330,0xaaa0aa0aaaa0aa0aa8a88a8aa8a88a8a333c33cc333c33ccf0f0c0c0fcffccccaaaa0a00a0a0000088cc08cc88cc08cc7577050075770500aa00aa02aa00aa02,0x444444cc4c4c4ccc88aaf8f888aaf8f88888f8fa8888f8faaa00aaa0aa0aaaaa55fff50055fff50033cc333c33cc333ccc33cc3ccc33cc3ca8a888aaa8a888aa,0xaa8888aaaa8888aa88aaaa8888aaaa88c0f0f0c0c0f0f0c03f333f3f30303030888888aa8a8a8aaaaaaaaa22a2a2a222aaaaaa88a8a8a888ffaaff00ffa0ff00,0xff00fff8ff00fff8ff00f800ff00f800fff8ff00fff8ff00ffffffff00f800f8000000f8000000f8ffff00f8ffff00f80000fff80000fff8000ff000000ff000,0xff70ff00ff70ff0070ff000070ff0000ff8f0000ff8f00000000ff700000ff70f800f8f8f800f8f8f8f800f8f8f800f800f8f8f800f8f8f8ff07ff00ff07ff00,0xf0f0f0f070007000f0f07000f0f0700080f0000080f0000fffff7f0fffff7f0fffff080fffff080ff8fff00ff8fff00ff00ff70ff00ff7000ff007000ff0070,0x7f770f007f770f008880fff08880fff0ff80fff0ff80fff0fff0ff80fff0ff80f0ff8088f0ff8088fff08880fff088807f0f7f0f770077007700070077000700,0x8800880888008808888088008880880000f8008800f80088f8ff8888f8ff8888ffff8f88ffff8f8888f8000088f80000888f888f000000008888f8888888f888,0xf5fff000f5fff0000fff0a000fff0a00faf000f0faf000f000f0faf000f0faf044ff44cc44ff44ccbb33bb00bb33bb00bb30bb30bb30bb308808880088088800,0xfbf3faf0fbf3faf0050f040c050f040c50f040c050f040c045cf000045cf0000ffffba30ffffba30ffffffff54fc54fc000054fc000054fc54fc000054fc0000,0x45cf44cc45cf44cc2200323022003230eeccfefceeccfefc54fc44cc54fc44ccfaffaa00faffaa00ff0faa00ff0faa0000000000bb33aa0040c050f040c050f0,0x3c3c00003c3c00003c003c003c003c0000ffc0c000ffc0c0fff0c0c0fff0c0c0c0ffc0f0c0ffc0f0003f0030003f0030aaffaa000000000055ff55cc55ff55cc,0x300fff00300fff0fcfcf000fcfcf000ffffffff57005700a8ff0000a8ff0000ffff5700ffff5700303f3030303f303000cf00c000cf00c0cfc0c0c0cfc0c0c0,0xf0fc00fcf0fc00fcfcf0fc00fcf0fc00000c00fc000c00fc0f00fffc0f00fffcfffc0f00fffc0f000c00fcfc0c00fcfcfcfc0c00fcfc0c00fff00300fff00300,0xfcfffc00fcfffc000fff0fff00fc00fcff03ff03f000f00000fcf0fc00fcf0fcfc00fcf0fc00fcf000fc000c00fc000cff03f000ff03f00003ff00f003ff00f0,0xff0cf000ff0cf000a800a8a8a800a8a8a8a8a800a8a8a800aa00aaa8aa00aaa80303ff000303ff00aaa8aa00aaa8aa00fffc00fcfffc00fcfff3fff3f0f0f0f0,0xfcff0c0cfcff0c0cf3f30300f3f303000c0cff000c0cff00fff30f00fff30f000c00fff00c00fff0f0ff000cf0ff000cfff00c00fff00c000cff00f00cff00f0,0xfff030f0fff030f0fcf000f0fcf000f08a008a8a8a008a8aaa00aa8aaa00aa8a00ff303000ff3030fff03030fff0303030ff30f030ff30f0ff30f030ff30f030,0xf3fcf3fcf3fcf3fc30c030c030c030c033fff0f033fff0f0cc00fff0cc00fff0f3fff000f3fff000ffffcc00f0f0c000f0ffc000f0ffc000fff0cc00fff0cc00,0xccf0cc00ccf0cc00cc0fcc00cc0fcc0033ff33f033ff33f0ffffffff33cc33cc000033cc000033cc33cc000033cc0000c030c030c030c030030c030c030c030c,0xf300f300f300f30ffccf000ffccf000aaffaa88aaffaa88aa88faf8aa88faf800000000ccffcc00330f3300330f3300fcffcc00fcffcc0033ff030033ff0300,0xf0fcf000f0fcf000f0fc000cf0fc000c0fcc00cc0fcc00cc00cc0fcc00cc0fccf0cc00ccf0cc00ccf0ccffccf0ccffccfffc00f0fffc00f0fff00030fff00030,0xfffffffff0fc00cc00ccff0000ccff0000ccf0f000ccf0f0fff300f0fff300f0ff33f000ff33f000fff000c0fff000c0f0fff030f0fff0300fc00fc00fc00fc0,0xccff0c00ccff0c003300fff03300fff0fcfff000fcfff000f0ff3000f0ff3000fff03300fff03300fff0c0f0fff0c0f088aaf8fa88aaf8faffffffff00ccf0fc,0xff33ffccff33ffcc3300cc003300cc0003030c0c03030c0cf3f3fcfcf3f3fcfcffccfff0ffccfff0ffffffff00fc00f00cfc00f00cfc00f0f3ff3300f3ff3300,0xffffffff5500770000cc00f000cc00f0ff33fff0ff33fff0ccccfff0ccccfff03333fff03333fff0ccccf000ccccf000cc003300cc003300003300cc003300cc,0xff00f030ff00f03000ff30f000ff30f0000f00cc000f00ccfff0cfc0fff0cfc0aaa08880aaa08880555f444c555f444caafa88f8aafa88f85550777055507770,0x3f300f003f300f00aa80aaa0aa80aaa0ff00f3f0ff00f3f000ffc0f000ffc0f0aaa0aa80aaa0aa80fff0ffccfff0ffcc00fff0fc00fff0fcff00fcf0ff00fcf0,0xfff0f000fff0f00088888aaa88888aaa0fffff000fffff00000000003f330f003f330f0000000000bbb3aaa0bbb3aaa08880aaa08880aaa0f0f0f0f0fff3fff0,0xcccfccc0cccfccc0333f3330333f3330333c333c333c333caa0aaa0aa000a0000fff000000f000000fff0ff00fff0ff000000ff000000ff00ffc0ffc0ffc0ffc,0xff00f000ff00f000f000ff00f000ff0aaa00a00aaa00a00000ff0f0000ff0f00f0ffff00f0ffff03f3f3f3f33303330fffc000cfffc000c000cfffc000cfffc,0xaaaa2a22aaaa2a22aaaa8a88aaaa8a88cfccc0cccfccc0ccc0cccfccc0cccfccc3ccc3ccc3ccc3ccaa8a8888aa8a8888aaaa88a8aaaa88a88888aaa88888aaa8,0xc0ccc000c0ccc000303303003033030888a88aa888a88aaaaa2aa22aaa2aa22aaa8aa88aaa8aa88444c44cc444c44cca8aa8888a8aa8888ff003f00ff003f00,0xaa22aa2aaa22aa2a44cc44c444cc44c4ff00fc0cff00fc0c00ff0cfc00ff0cfccccccfc0cccccfc033333f3033333f3033333c3c33333c3c0303330003033300,0x88aa888a88aa888aaa22aaa2aa22aaa2aa88aaa8aa88aaa844cc444c44cc444caa88aa8aaa88aa8a88aa88a888aa88a8ffff00c0ffff00c0f0fcf0f0f0fcf0f0,0xf0f00000f0f000c0f0c0c0ccffcccc3333330030303000000000cc0c0c0cccffffffccfcfcfccccccccc00c0c0c00088a888aa88a888aa44ccc4cc44ccc4cc,0xfffff8f8fffff8f8fff8fff8fff8fff8f0f00ff0f0f00ff0ccccf0ccccccf0cccccc33cccccc33ccccccccf0ccccccf0333333cc333333ccf00000f0f00000f0,0xf888f888f888f8880f0f08080f0f080800770000007700000f080f080f080f08f080f080f080f080ffffffff7070707000700070007000700707000007070000,0x3f0000003f00ffffffff50f050f050f0000050f000008888ff888888ff88ff888888ff8888888f8f88888f8f888877777070777770708f888f888f888f88,0xf3000000f300ffffff0cffffff0cff0c0000ff0c00000000fc000000fc00c0c0ffc0c0c0ffc0c000ff00c000ff00ff3fff00ff3fff00c0ff0000c0ff0000,0xfffff0fcfffff0fcf0fc0000f0fc0000f0f0fffcf0f0fffcfcf00000fcf000003000ff003000ff000000cf000000cf00fff3ff00fff3ff000cff00000cff0000,0xc0f000f0c0f000f0cf000f00cf000f0003000f0003000f000c0f0c0f00000000fffffffff3f0f3f00fcf00cc0fcf00ccfff3f0f0fff3f0f00f0f000c0f0f000c,0xf000fc00f000fc00ff00ccccff00cccc000000000f0f0c0c0f0f0c0c00000000f000f300f000f300f0f0ccccf0f0cccc0f0fcccc0f0fcccc0f000c000f000c00,0xf300f000f300f00000f0ccfc00f0ccfcf000fcccf000fccc00f0c0f000f0c0f00f00cf000f00cf00fff0ff30fff0ff300f0003000f00030000f000fc00f000fc,0xcc0c0000cc0ccccc000ccccc000cccccfffcccccfffcffff000cffff000c3333300033333000ccccc000ccccc0003f000f003f000f000c000f000c000f00,0xc0cc00ccc0cc00cccfccffcccfccffcc3033000030330000c0cc0000c0cc0000ccccc0ccccccc0cccccccfcccccccfcc00c0cccc00c0cccccc0c0000cc0c0000,0xfcccffccfcccffcc33033300330333003f0033003f003300cf00cc00cf00cc008a8a88888a8a888800ccc0cc00ccc0ccffcccfccffcccfcc00cc0ccc00cc0ccc,0xaaaa88aaaaaa88aaf3f3f3f0f3f3f3f0aaaaaa22aaaaaa22aaaaaa88aaaaaa88ff0f0f0f00000000aa0a0a0aaa0a0a0a0f0c0c0c0f0c0c0c0ccc00cc0ccc00cc,0xc0c0ccccc0c0cccc]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[3,4],[0,1,2,5,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,0x80]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 63 64 65 0xfff s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0xa1311a64808d0cfe19f469a9974a54c7098a130c260967ca19ec33c86770e1da099]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
def s0_x_2:=toC256 s0_d_2
def s0_d_3:=s0s 12 [0x1404c0f87a06a60ba41f38239030e050c076804f]
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nx:=s0_x_2) (s0h 12 3 [0x340d00d]) s0_cfg s0_l_2 rfl (by decide+kernel)
def s0_x_3:=toC256 s0_d_3
def s0_d_4:=s0s 1 [63]
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nx:=s0_x_3) (s0h 6 3 [0]) s0_cfg s0_l_3 rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 5:=lowSearch s0_B s0_l_4 (by decide+kernel)

def s1_T:Nat:=0x188018801880188
def s1_R:List Nat:=[0,1,2,3]
def s1_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[8,0x80,0x100]
def s1_QM:List Nat:=[1,2,4,16,32,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 0x1fff 0x2000 0x4002001 0x7fffffffff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in4 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_5:=s1s 1 [0x7f]
theorem s1_l_5:LevelN true s1_T 5 s1_d_5:=levelStep_fast (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 4) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 6:=lowSearch s1_B s1_l_5 (by decide+kernel)

def s2_T:Nat:=0xe8e8e8e8e8e8e8e8
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[3,5,6,7],[0,1,2,4])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[8,32,64,0x80]
def s2_QM:List Nat:=[1,2,4,16]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [63]
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 4:=lowSearch s2_B s2_l_3 (by decide+kernel)

def s3_T:Nat:=0xaae8aae8aae8aae8
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[3,5,6,7,9,11,13,15],[0,1,2,4,8,10,12,14])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s3_QM:List Nat:=[1,2,4,16,0x100,0x400,0x1000,0x4000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 0xff 0x100 0x101010101010101 0xffffffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 15 [0xbd02221efbd29a668f4c7098a6d32c7a6184c13637a3da041f4971bb1e3de05757]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 12 [0x280981f0f40d4c17483e70472061c0a180ed009f]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 9 4 [0x340]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 1 [0x7f]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 6 4 [0]) s3_cfg s3_l_4 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 6:=lowSearch s3_B s3_l_5 (by decide+kernel)

def s4_T:Nat:=0x8ad88ad88ad88ad8
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x3333333333333333,5,[0,3,2],false):=mkSlice (w:=0) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x3333333333333333,5,[0,3,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x8000]
def s4_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000,0x2000,0x4000]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [0x7f]
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 4) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 6:=lowSearch s4_B s4_l_5 (by decide+kernel)

def s5_T:Nat:=0xacacacacacacacac
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[2,3,5,7],[0,1,4,6])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,32,0x80]
def s5_QM:List Nat:=[1,2,16,64]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 15 16 0x1111 0xffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [63]
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nx:=[]) (s5h 0 3 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 3:=lowSearch s5_B s5_l_2 (by decide+kernel)

def s6_T:Nat:=0x2e2e2e2e2e2e2e2e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,2,3,5],[0,4,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,32]
def s6_QM:List Nat:=[1,16,64,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 15 16 0x1111 0xffff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [63]
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nx:=[]) (s6h 0 3 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 3:=lowSearch s6_B s6_l_2 (by decide+kernel)

def s7_T:Nat:=0x88b088b088b088b0
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[16,32,0x80,0x800,0x8000]
def s7_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 2 [0x162e09d]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 5 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
def s7_x_3:=toC256 s7_d_3
def s7_d_4:=s7s 1 [0x7f]
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nx:=s7_x_3) (s7h 3 5 [22]) s7_cfg s7_l_3 rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 5:=lowSearch s7_B s7_l_4 (by decide+kernel)

def s8_T:Nat:=0xa8aca8aca8aca8ac
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s8_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [0x7f]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 4:=lowSearch s8_B s8_l_3 (by decide+kernel)

def s9_T:Nat:=0xa8abec88a8abec88
def s9_R:List Nat:=[0,1,2,3,4]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,2,10),(4,0,16)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xf0f00000f0f0,4,[0,1,3],false):=mkSlice (w:=4) s9_B s2_B s2_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0x3333000033330000,3,[3,2,0],true):=mkSlice (w:=16) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0x3333333333333333,5,[0,2,4,3],false):=mkSlice (w:=0) s9_B s7_B s7_L (by decide+kernel)
theorem s9_s_3:SliceProp true s9_R s9_T (0x2222222222222222,3,[2,4,3],false):=mkSlice (w:=1) s9_B s5_B s5_L (by decide+kernel)
theorem s9_s_4:SliceProp true s9_R s9_T (0x505050505050505,5,[1,3,4],false):=mkSlice (w:=0) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_5:SliceProp true s9_R s9_T (0xf000f000f000f,3,[0,4,1],false):=mkSlice (w:=0) s9_B s5_B s5_L (by decide+kernel)
theorem s9_s_6:SliceProp true s9_R s9_T (0xff00ff00ff00ff,4,[0,4,1,2],false):=mkSlice (w:=0) s9_B s8_B s8_L (by decide+kernel)
theorem s9_s_7:SliceProp true s9_R s9_T (0x5555555555555555,6,[1,3,2,4],false):=mkSlice (w:=0) s9_B s1_B s1_L (by decide+kernel)
theorem s9_s_8:SliceProp true s9_R s9_T (0xf0f00000f0f0000,3,[3,1,0],true):=mkSlice (w:=16) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_9:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s9_B s3_B s3_L (by decide+kernel)
theorem s9_s_10:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f,6,[1,0,4,3],false):=mkSlice (w:=0) s9_B s4_B s4_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xf0f00000f0f0,4,[0,1,3],false),(0x3333000033330000,3,[3,2,0],true),(0x3333333333333333,5,[0,2,4,3],false),(0x2222222222222222,3,[2,4,3],false),(0x505050505050505,5,[1,3,4],false),(0xf000f000f000f,3,[0,4,1],false),(0xff00ff00ff00ff,4,[0,4,1,2],false),(0x5555555555555555,6,[1,3,2,4],false),(0xf0f00000f0f0000,3,[3,1,0],true),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f,6,[1,0,4,3],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
 · exact s9_s_3
 · exact s9_s_4
 · exact s9_s_5
 · exact s9_s_6
 · exact s9_s_7
 · exact s9_s_8
 · exact s9_s_9
 · exact s9_s_10
def s9_C:=uC [0x9318040e20c424410848c9841a0701118440e12230081c204848c888320918020e206424200205038c510a18320e2064286442090388090919110741221a1068102008388390908220830c41c208838c210710220830242861c83882909107208024628810409070832082024104148200800e01802804006008008002c,0xc38c320701218540e12030281c64c209038490c0a0705]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[3,7,10,11,13,14,15,16,17,19,21,23,27,29,31],[0,1,2,4,5,6,8,9,12,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s9_QM:List Nat:=[1,2,4,16,32,64,0x100,0x200,0x1000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s9_C16:=toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 49 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (191,9) else (135,9)) else (bif bt v 8 then (127,9) else (118,9))) else (bif bt v 7 then (17,8) else (14,8))) else (bif bt v 6 then (65540,7) else (16,7))) else (bif bt v 5 then (bif bt v 6 then (12,7) else (11,7)) else (65539,6))) else (bif bt v 4 then (bif bt v 5 then (65538,6) else (10,6)) else (bif bt v 5 then (8,6) else (5,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (4,6) else (3,6)) else (65544,5)) else (bif bt v 4 then (65543,5) else (9,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (7,5) else (6,5)) else (65542,4)) else (bif bt v 3 then (65541,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (2,4)) else (1,3)) else (0,2)))
def s9s:=Packed.states g_in5 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [0x15699ed067d1]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 52 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
def s9_x_3:=toC256 s9_d_3
def s9_d_4:=s9s 18 [0x15699e9368507c4bc8296713751e6aa1f4db44d90ef43616ed18559c7c7c4ca850827e21e9ae59904be54e926aa6620a9a687a68be4cc4146f5079c7c53e7e3]
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nx:=s9_x_3) (s9h 3 52 [0x4b29f]) s9_cfg s9_l_3 rfl (by decide+kernel)
def s9_x_4:=toC256 s9_d_4
abbrev s9L5:=LevelN true s9_T 5
theorem s9g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 4 49 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_x_4 Wp hs=true):s9L5 Wp:=levelStep_fast (nx:=s9_x_4) hs s9_cfg s9_l_4 rfl h
def s9d5_0:=s9s 32 [0x2908fa9f175a6625e30ebb69d0d361a647e9c2391a5c7da547e1da25ebb6930d221a3c7e28fad3ed1a7ef7a6f9fb4597b4487c520e57b438dea6e53e290d06f52f10540ab0ed47c6f48e14fa5e37a853e5bd261c7c1da7f3]
set_option maxHeartbeats 0 in
theorem s9l5_0:s9L5 s9d5_0:=s9g5 (s9h 23 52 [0x11a7eba1f0dce8488c26709e8bbd1]) (by decide+kernel)
def s9d5_1:=s9s 32 [0x4d71f8c4897a3e6b247e277209d08189f88a44128f9f7b45db5586a90d4e3f35942097c8d4a1bd21897c7c9b518fce350a2fa4f854cfb34d503574e34de91f6a34f8ec5151a7d3447fa0bad1d882b02ac47d8f4d36897882a05588fa3e5d63d9c11f687eb]
set_option maxHeartbeats 0 in
theorem s9l5_1:s9L5 s9d5_1:=s9g5 (s9h 32 55 [0x64f80489f190dc1904047702441a75419024492925]) (by decide+kernel)
def s9d5_2:=s9s 32 [0xc13ac4fe302ddb320a9d23f56cfe205ba6f49b310568c74156d18bd231c7cd0f998c886aa0335da0647e22935ca1f0cd18f0ab1914fb5b8fc6951f0c70644f8f6b51fd24f9c2a157b5986b11fb44386b6af6af1f9c3f35db56bf]
set_option maxHeartbeats 0 in
theorem s9l5_2:s9L5 s9d5_2:=s9g5 (s9h 47 60 [0x770f86e240c1f026f886440a854193c104024e2a3ab821b54752f3c]) (by decide+kernel)
def s9d5_3:=s9s 32 [0x1311c83f70c14ffc3f70e272a7a34a2268141828f897a767ee418f1791bce0a207c78bc87e1844d4f381aa9d8d28e47fe205ba5e19a35620a8156713e34e7ee1c0ef5d85587c4be821ae80c9a7c4de90e6082a055d04b8dfb7]
set_option maxHeartbeats 0 in
theorem s9l5_3:s9L5 s9d5_3:=s9g5 (s9h 25 63 [0x2404a424246410410a4e56787d7a050]) (by decide+kernel)
def s9d5_4:=s9s 32 [0xff672ddc0d010383550193a53ed8e3f14818fed3ed8a3f2083be23948fe53ed867e6c21f18b27864e74fb608fc69d3e25e18415a1f0f35f46bf4bb5ea0a47da1afaae156420a81565da8f8979a4efe10988a5f]
set_option maxHeartbeats 0 in
theorem s9l5_4:s9L5 s9d5_4:=s9g5 (s9h 25 69 [0x9c9c1f5243e97df3a1380ce29c]) (by decide+kernel)
def s9d5_5:=s9s 3 [0x4bc82052063635f]
set_option maxHeartbeats 0 in
theorem s9l5_5:s9L5 s9d5_5:=s9g5 (s9h 4 67 [0x43e3]) (by decide+kernel)
def s9_d_5:=((s9d5_0++(s9d5_1++s9d5_2))++(s9d5_3++(s9d5_4++s9d5_5)))
theorem s9_l_5:s9L5 s9_d_5:=(LA (LA s9l5_0 (LA s9l5_1 s9l5_2)) (LA s9l5_3 (LA s9l5_4 s9l5_5)))
def s9_x_5:=toC256 s9_d_5
abbrev s9L6:=LevelN true s9_T 6
theorem s9g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 5 49 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_x_5 Wp hs=true):s9L6 Wp:=levelStep_fast (nx:=s9_x_5) hs s9_cfg s9_l_5 rfl h
def s9d6_0:=s9s 32 [0xa423e85d63f7ded17efbce2fdf1dc47c54d3d1483861d138436783ff0148410320e0ed4703b4fad1b3403b5b2d1b24381da37a89d61a29f4d09491a21c5fbe0ed77]
set_option maxHeartbeats 0 in
theorem s9l6_0:s9L6 s9d6_0:=s9g6 (s9h 249 52 [0x2d5b95ec0641c8cac204711763b66d9960e0deb251081b1f172820a2910ce20c57a3c4c33207b9d031f82ed037d1de2b2c973d22c25a65d902f5848918b0aeda0c57884c762b4343456619b07b187e0cb29596794769a9158674955bd2aa33b124aa8eb0a64933b48902b522aee32796ae23582a56be2ce5ab9d8c2082085cb2,0x612244598963b183f6485672c7]) (by decide+kernel)
def s9d6_1:=s9s 32 [0x52062f8c49f8adcfbc7fa12927da21c3f8c4be4dc52064d09497ed11f79c5fbe5bb6a8a9a369868d5d7e9c62a6b73ed0e08f951a3688276a0a42081907108fe87f]
set_option maxHeartbeats 0 in
theorem s9l6_1:s9L6 s9d6_1:=s9g6 (s9h 240 91 [0x69e6690b194068e0067e3c019b80065e0dc18e14ded964a82f43a5be00c5c9701938682f0017f8ec37060c862018f986d86b1964280c5c0ccdf67401879b2833492a79d9d9c4c0d835e8f1309abc060e108060e3acdf681fa2005fe1b00bbcbb691157a40cc76a3ab1bc05ee0f6005de68ea1bda229e76dbc5eb5784a3013c,0xd07e4a9114400e5cb8c30305bc071e0070e479dbe00d9cd01ab89c63a8100dfc3b8c037700dbc00cbc9334059c06ce601af90c006ae]) (by decide+kernel)
def s9d6_2:=s9s 32 [0x2759c40a5f9c60bb15f0d036b8fc521040c8393425246887282082065b84ea3f3a48d10e3e4dc32524fb443832285420d6c1f9870624d651c1892097f]
set_option maxHeartbeats 0 in
theorem s9l6_2:s9L6 s9d6_2:=s9g6 (s9h 366 112 [0x6044f24303bfc6f41bec0088e7fbfc663ceb6f2a7aa010dd7f020b807eede2e042f0300213afe78c041f00f9c00417003c70103c0c080e57f01fb9ab80fbc7f007be01df900ebc7803e700f7d38c0c0301eb9585400f3c7f403c700efc2dec819fc0075e06532305f57901d395d54379460c324032720c039f4f336555c54867,0x1387c42026f8bea5b8cc75b3831380135cb7df18097e404cf1d6cf5b804c713812fc64518134096e6c0257bb107e34e0df64e39e75b716f29e0121c1b8c8eb06e0129c0049f0c35740093e43b8db6a090c0125c0123c04872023f91927c9e5c8a0477011bc360e04670111c21a902322bc53b6023399fe26d653f40117c04577,0x70a715b89464e5027f94e04f7013bc369aa360d7a3c5d8ec61d9b009ceed2b8a33f3b10c3675b5546]) (by decide+kernel)
def s9d6_3:=s9s 32 [0x77dbfbdf0ab688d176b440a41cbf6869762f61df13107036c81c3f7470e060a3434a82268297efbc82fdf78641c9a1291fdfd9c688e1c4ef7f]
set_option maxHeartbeats 0 in
theorem s9l6_3:s9L6 s9d6_3:=s9g6 (s9h 290 160 [0x8d0c8771a42cd20464f12f1d8771a4a4c2366bd07236b5e8f135125306fb44fce71ca39b1da6c09899384d4d8091e469596071322726c09e0972d9d5e234f1760a363373d939326a73224fcd0b4a421cdf4b1818a64286278c2249194286e37d9273246628e418dc58694126a8d34e69577c24269bed03f4189098bb48a99193,0x72c84f0419818e2a4ea99293d3140f2a813d3206608050db3abc4341caa276609db05302b04ce6542726523ec9e9ce08cec60fc423c9d9a2d71a1064929824853b33df0ba]) (by decide+kernel)
def s9d6_4:=s9s 32 [0x4b86db1f8a40c13a9fa4041c05283fb0e52f88d05bafc81521c9f7291faa7e1820d3ef78c59fbde26e139c052fc823ef0c9a129345fb4f7c415a2200bf]
set_option maxHeartbeats 0 in
theorem s9l6_4:s9L6 s9d6_4:=s9g6 (s9h 323 156 [0xb2316e2060637223e698f3645cf1018bc0189c300c3e3c4062736c39b95a30313903b31b9582761c1ab8c8771bcd5201d0ee379a8187c80c2e68d23c1805df02181b308634a0183c7fcf00a2e0819ce0517013fc5b806070c20b7c430143c34a1c5510715c2a7ffe1f22b096741205cf0143c71502e387ff10c0b9e0153b25d8,0x3c474f186a5c0cee619dbe2190300cde032383f7c994120c033380b1e0608f08f99e21b027b9c706ae0bb40df473c5d80cde03338f10197c877c21a6c0195c064f2f3e06070149c93d261572ed54064f0e016bc978a7103573eaa461d9e80a3e076e7f9d6a306ae058f17206571e64a184980c9e029780c8e031f840]) (by decide+kernel)
def s9d6_5:=s9s 19 [0x4bc36e8fc5104f8601f61a3633f904fce20de16e1aa1a3fd3f861c9f20064c2748ff4104f884bf]
set_option maxHeartbeats 0 in
theorem s9l6_5:s9L6 s9d6_5:=s9g6 (s9h 195 197 [0x54d41abf45f6a080b39a0b19b1c59d1253101adc1f00d5e034b819e2041bc18079db0685d8035780d4e3b0ae99e30844ec01a9cb96e01a9c7880d3e5bd1d2dc9d1e6f00d0e3eafd424e6a5444e36746a5c77106f4c01a7dbc5c00d2e03478401a1c8154e067f5f190564d840380d62a0693736033f8ac9a4341df10c278c85d8,0x35b8661ca2f607fe4caaa5]) (by decide+kernel)
def s9_d_6:=((s9d6_0++(s9d6_1++s9d6_2))++(s9d6_3++(s9d6_4++s9d6_5)))
theorem s9_l_6:s9L6 s9_d_6:=(LA (LA s9l6_0 (LA s9l6_1 s9l6_2)) (LA s9l6_3 (LA s9l6_4 s9l6_5)))
def s9_x_6:=toC256 s9_d_6
def s9_d_7:=s9s 20 [0x50200301c34009d1480418680d038181fd00f8dc6440c48153023e061c076bf]
set_option maxHeartbeats 0 in
theorem s9_l_7:LevelN true s9_T 7 s9_d_7:=levelStep_fast (nx:=s9_x_6) (s9h 588 52 [0xec28ad55cb0d622afabfd40839dd5429655ee711b59d2fc70dc66cf8943928a16b5ac72ffab190ad6c313536ac54bf0eca54b4b6f4f12c61176594536a0ac166efc58417a83afb5ae8899761621608d6096540b16da2fc7a07d441c5c82b02b4d8ad685605941d6b07a048aec3d88218568bf0ea5ad02b1b15adab16b07a78ba,0xcc567517ec2e28659554ea2c1612dc6066d95aa9ea90d622a5841cd28caaaa971782816d3232608cb59d2fc643b8d10c04c4c56b41b8cc2f2502a1564c146ea4e4ddaca528ab665cea0c40cd082b16b6c1d04a4e24c299538a8d67e3d88ee7e5428771a484c16159d57ec2e2815adb15ad697710b0989195a4b7c859506954aa,0xd299c8c22eb125023a4e289d4515632d756bca0cc088c9b2032a64f4c4e590a76fa0b9446020262cc69812f203dac97e225d13c6420e546b930a8150abf580aa8295d52cfea95b559d4e0a41cc3792b31645456af5581c662a0640ccf0422e6494cbe988386d5daa96b954d8a404c40594c9c9a59c8bac1ecf18262b68771a5c,0x525554ab958eb516caf353e291d3026e6504c]) s9_cfg s9_l_6 rfl (by decide+kernel)
def s9_x_7:=toC256 s9_d_7
def s9_d_8:=s9s 1 [0xff]
theorem s9_l_8:LevelN true s9_T 8 s9_d_8:=levelStep_fast (nx:=s9_x_7) (s9h 17 52 [0x16b2dc15ad6b06fd6bead7]) s9_cfg s9_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L:LowN true s9_R s9_T 9:=lowSearch s9_B s9_l_8 (by decide+kernel)

def s10_T:Nat:=0x8e8e8e8e8e8e8e8e
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
def s10_Z:List SliceD:=[]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=fun _ h=>by cases h
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[1,2,3,7],[0,4,5,6])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide+kernel)
def s10_PM:List Nat:=[2,4,8,0x80]
def s10_QM:List Nat:=[1,16,32,64]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 0 15 16 0x1111 0xffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [63]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 3 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 4:=lowSearch s10_B s10_l_3 (by decide+kernel)

def s11_T:Nat:=0x6666666666666666
def s11_R:List Nat:=[0,1]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[1,2],[0,3])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide+kernel)
def s11_PM:List Nat:=[2,4]
def s11_QM:List Nat:=[1,8]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 0 3 4 5 15 s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in2 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_2:=s11s 1 [31]
theorem s11_l_2:LevelN true s11_T 2 s11_d_2:=levelStep_fast (nx:=[]) (s11h 0 3 [0]) s11_cfg (LevelN_nil true s11_T 1) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 3:=lowSearch s11_B s11_l_2 (by decide+kernel)

def s12_T:Nat:=0x8be88be88be88be8
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s12_B s6_B s6_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s12_B s5_B s5_L (by decide+kernel)
theorem s12_s_5:SliceProp true s12_R s12_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0x5555555555555555,5,[1,2,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
 · exact s12_s_4
 · exact s12_s_5
def s12_C:=uC [0x1182028140384150288390500d10440a20641443420d0288290510710640a1024144108288090508320a20c414028040060080080013]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[3,5,6,7,8,9,11,15],[0,1,2,4,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[8,32,64,0x80,0x100,0x200,0x800,0x8000]
def s12_QM:List Nat:=[1,2,4,16,0x400,0x1000,0x2000,0x4000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 19 0xff 0x100 0x101010101010101 0xffffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (65538,8) else (29,8)) else (bif bt v 7 then (28,8) else (26,8))) else (bif bt v 6 then (bif bt v 7 then (25,8) else (23,8)) else (bif bt v 7 then (22,8) else (9,8)))) else (bif bt v 5 then (bif bt v 6 then (65540,7) else (43,7)) else (6,6))) else (bif bt v 4 then (bif bt v 5 then (5,6) else (4,6)) else (65544,5))) else (bif bt v 3 then (bif bt v 4 then (65539,5) else (8,5)) else (65542,4))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (7,4)) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_2:=s12s 2 [0x1b29660a01857a3]
theorem s12_l_2:LevelN true s12_T 2 s12_d_2:=levelStep_fast (nx:=[]) (s12h 0 22 [0]) s12_cfg (LevelN_nil true s12_T 1) rfl (by decide+kernel)
def s12_x_2:=toC256 s12_d_2
def s12_d_3:=s12s 11 [0x27aa1c2bc6a586dbe89e6870af0f160cd94a163e15015b20e15e30ec34f143876857963e0d00ca27]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=s12_x_2) (s12h 4 22 [0x17ccf9]) s12_cfg s12_l_2 rfl (by decide+kernel)
def s12_x_3:=toC256 s12_d_3
abbrev s12L4:=LevelN true s12_T 4
theorem s12g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 3 19 0xff 0x100 0x101010101010101 0xffffffffffffffff s12_PM s12_QM s12_C16 s12_x_3 Wp hs=true):s12L4 Wp:=levelStep_fast (nx:=s12_x_3) hs s12_cfg s12_l_3 rfl h
def s12d4_0:=s12s 32 [0x40528c74072c8384c68f23b2bb461ca058f870bd688f4f72c97d84f7cd0b1f1c3c47c63503fcae71f163e1c2bc61d6d3c43e50b31c3c461d6dbac37486e71f3ff508f247caaedca3e15e3b0ed2858f8e8063e1da1e2b6dc61b847c6f53cfa4a37]
set_option maxHeartbeats 0 in
theorem s12l4_0:s12L4 s12d4_0:=s12g4 (s12h 26 22 [0x622d93bb169a6f8e90ad7d667f1de]) (by decide+kernel)
def s12d4_1:=s12s 7 [0x57a3640d4942c7c39b2a1528f43c4a31cd94b3d]
set_option maxHeartbeats 0 in
theorem s12l4_1:s12L4 s12d4_1:=s12g4 (s12h 22 27 [0x6faf96bf8edf97fc7e10acb7f51f1]) (by decide+kernel)
def s12_d_4:=(s12d4_0++s12d4_1)
theorem s12_l_4:s12L4 s12_d_4:=(LA s12l4_0 s12l4_1)
def s12_x_4:=toC256 s12_d_4
abbrev s12L5:=LevelN true s12_T 5
theorem s12g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 4 19 0xff 0x100 0x101010101010101 0xffffffffffffffff s12_PM s12_QM s12_C16 s12_x_4 Wp hs=true):s12L5 Wp:=levelStep_fast (nx:=s12_x_4) hs s12_cfg s12_l_4 rfl h
def s12d5_0:=s12s 32 [0x6887104e68227c8682f682f8ca8778888d83e595da21c7cbe9927430c500de21bbc37684cd0288590922818743ff07ca0510b2124501da837a0fa5f]
set_option maxHeartbeats 0 in
theorem s12l5_0:s12L5 s12d5_0:=s12g5 (s12h 183 22 [0x15c98f21d324ba90d85d76157a59b78b809fb0f198cbbc1d5b625e2ccb16b6a87c5419a32628e1ec3f23870f78957232de20dbc4bb0b42b03ee7ae22cc52c8168b075130b8a94657ebe89f204e1e15a396522264ab1532]) (by decide+kernel)
def s12d5_1:=s12s 24 [0xaf1f288e352591a0f144052c82660b01ab1f68593c634f9769d38074c0e070a341febe588e284f7b9329f13b02c84a837]
set_option maxHeartbeats 0 in
theorem s12l5_1:s12L5 s12d5_1:=s12g5 (s12h 189 50 [0xdde65b1654dfcb9df8503a9a2d36dc439432cbc4083d4ec2b2667e7712f948f98af1b2030f48161ba5c09783e6408dd762233d8d31811167770f5fb1685c5c8307aa3f6ab4db878d762f210648f6f518362642040e96e302ec4a828]) (by decide+kernel)
def s12_d_5:=(s12d5_0++s12d5_1)
theorem s12_l_5:s12L5 s12_d_5:=(LA s12l5_0 s12l5_1)
def s12_x_5:=toC256 s12_d_5
def s12_d_6:=s12s 18 [0x5016048280d01a070301404c0f87a02a6047c1a983e7030e03b5f]
set_option maxHeartbeats 0 in
theorem s12_l_6:LevelN true s12_T 6 s12_d_6:=levelStep_fast (nx:=s12_x_5) (s12h 273 22 [0xb0ac3e9fb914317afb7c945667e3ebadc260c3ed0911fc3a22646dc8190cf25b9e24e7bedcc46b50be2119c9702164c6b0dc1905da64cbfc6478987458446470c07345c384f219b489b7f8bcc11c2042b1f62d8a4cc241c3eea90253048a384dc870b502c4c2c3461fe25108fbc4416628c081751188b22d873ec588e04e7101,0x776242586c8dd1e1117]) s12_cfg s12_l_5 rfl (by decide+kernel)
def s12_x_6:=toC256 s12_d_6
def s12_d_7:=s12s 1 [0x7f]
theorem s12_l_7:LevelN true s12_T 7 s12_d_7:=levelStep_fast (nx:=s12_x_6) (s12h 10 22 [0xe739ce739ceb]) s12_cfg s12_l_6 rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 8:=lowSearch s12_B s12_l_7 (by decide+kernel)

def s13_T:Nat:=0x80aff8a080aff8a0
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,0,16)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xcccccccccccccccc,8,[0,2,3,4],false):=mkSlice (w:=2) s13_B s12_B s12_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xcccccccccccccccc,8,[0,2,3,4],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[5,7,11,12,13,14,15,16,17,18,19,21,23,31],[0,1,2,3,4,6,8,9,10,20,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[32,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x80000000]
def s13_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s13_C16:=toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in5 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_8:=s13s 1 [0xff]
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nx:=[]) (s13h 0 4 [0]) s13_cfg (LevelN_nil true s13_T 7) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L:LowN true s13_R s13_T 9:=lowSearch s13_B s13_l_8 (by decide+kernel)

def s14_T:Nat:=0x8ab28ab28ab28ab2
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[0,2,1],false):=mkSlice (w:=0) s14_B s10_B s10_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,5,[2,3,1],true):=mkSlice (w:=1) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff,4,[0,2,1],false),(0xaaaaaaaaaaaaaaaa,5,[2,3,1],true)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
 · exact s14_s_3
def s14_C:=uC [0x11a20080c2384050188188120310320620e40c4008188090308120610440c41481881103006008008000f]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,4,5,7,9,11,15],[0,2,3,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,16,32,0x80,0x200,0x800,0x8000]
def s14_QM:List Nat:=[1,4,8,64,0x100,0x400,0x1000,0x2000,0x4000]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 15 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65539,6) else (7,6)) else (65542,5)) else (bif bt v 4 then (20,5) else (5,5))) else (65544,3)) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_2:=s14s 3 [0xb1a6091c20b3e06827da3]
theorem s14_l_2:LevelN true s14_T 2 s14_d_2:=levelStep_fast (nx:=[]) (s14h 0 18 [0]) s14_cfg (LevelN_nil true s14_T 1) rfl (by decide+kernel)
def s14_x_2:=toC256 s14_d_2
def s14_d_3:=s14s 10 [0x58d3048e503e1b798e96424aa690e0e482e634499d0446833]
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nx:=s14_x_2) (s14h 6 18 [0x2e36e34b]) s14_cfg s14_l_2 rfl (by decide+kernel)
def s14_x_3:=toC256 s14_d_3
def s14_d_4:=s14s 22 [0x7881331f2c693c74c07f8f92388f2c8495cd21ca0b69f202f4fb44167b426298889f77ec1f7c592e73d2dbbc30df]
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nx:=s14_x_3) (s14h 32 18 [0x280d0a741a94a5294e6ef880d4ac1a9014]) s14_cfg s14_l_3 rfl (by decide+kernel)
def s14_x_4:=toC256 s14_d_4
def s14_d_5:=s14s 8 [0x160481a070501303e1e9f]
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nx:=s14_x_4) (s14h 95 18 [0x4553524fff5528ebff115b1d5a1b794b4c1c39167e10d730c8edccbdb4a196790df220e4ca6e61c8fa534841e1d8fa5b8]) s14_cfg s14_l_4 rfl (by decide+kernel)
def s14_x_5:=toC256 s14_d_5
def s14_d_6:=s14s 1 [0x7f]
theorem s14_l_6:LevelN true s14_T 6 s14_d_6:=levelStep_fast (nx:=s14_x_5) (s14h 6 18 [0x1bcde]) s14_cfg s14_l_5 rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 7:=lowSearch s14_B s14_l_6 (by decide+kernel)

def s15_T:Nat:=0x242024202420242
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xff00ff00ff00ff,5,[1,2,0],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xff00ff00ff00ff,5,[1,2,0],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[1,6,9],[0,2,3,4,5,7,8,10,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,64,0x200]
def s15_QM:List Nat:=[1,4,8,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 0x1fff 0x2000 0x4002001 0x7fffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_5:=s15s 1 [0x7f]
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 4) rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 6:=lowSearch s15_B s15_l_5 (by decide+kernel)

def s16_T:Nat:=0x18b818b818b818b8
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xff00ff00ff00ff00,5,[0,1,2],false):=mkSlice (w:=8) s16_B s0_B s0_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[8,16,32,0x80,0x800,0x1000]
def s16_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_5:=s16s 1 [0x7f]
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 4) rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 6:=lowSearch s16_B s16_l_5 (by decide+kernel)

def s17_T:Nat:=0x3ca03ca03ca03ca
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s17_B s0_B s0_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x5555555555555555,5,[1,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,64,0x80,0x100,0x200]
def s17_QM:List Nat:=[1,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_5:=s17s 1 [0x7f]
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nx:=[]) (s17h 0 4 [0]) s17_cfg (LevelN_nil true s17_T 4) rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 6:=lowSearch s17_B s17_l_5 (by decide+kernel)

def s18_T:Nat:=0x80ae80ae80ae80ae
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xcccccccccccccccc,3,[3,2,0],true):=mkSlice (w:=2) s18_B s6_B s6_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xcccccccccccccccc,3,[3,2,0],true)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[1,2,3,5,7,15],[0,4,6,8,9,10,11,12,13,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,4,8,32,0x80,0x8000]
def s18_QM:List Nat:=[1,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_4:=s18s 1 [0x7f]
theorem s18_l_4:LevelN true s18_T 4 s18_d_4:=levelStep_fast (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 5:=lowSearch s18_B s18_l_4 (by decide+kernel)

def s19_T:Nat:=0x80ee80ee80ee80ee
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s19_B s10_B s10_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,4,8,32,64,0x80,0x8000]
def s19_QM:List Nat:=[1,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s19_C16:=toC16 s19_t.cuts
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 1 [0x7f]
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nx:=[]) (s19h 0 4 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl (by decide+kernel)
theorem s19_L:LowN true s19_R s19_T 5:=lowSearch s19_B s19_l_4 (by decide+kernel)

def s20_T:Nat:=0x8aca8aca8aca8aca
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
def s20_Z:List SliceD:=[]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=fun _ h=>by cases h
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[1,3,6,7,9,11,15],[0,2,4,5,8,10,12,13,14])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x8000]
def s20_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000]
def s20_C16:=toC16 s20_t.cuts
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [0x7f]
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nx:=[]) (s20h 0 3 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl (by decide+kernel)
theorem s20_L:LowN true s20_R s20_T 4:=lowSearch s20_B s20_l_3 (by decide+kernel)

def s21_T:Nat:=0x808fba0a808fba0a
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,1,5),(3,4,12),(4,0,16)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false):=mkSlice (w:=4) s21_B s7_B s7_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xcc00cc00cc00cc,4,[0,4,2],false):=mkSlice (w:=2) s21_B s10_B s10_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,5,[0,2,1,4],false):=mkSlice (w:=8) s21_B s18_B s18_L (by decide+kernel)
theorem s21_s_3:SliceProp true s21_R s21_T (0xc0c0c0c0c0c0c0c,3,[0,4,3],false):=mkSlice (w:=2) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_4:SliceProp true s21_R s21_T (0xff00ff00ff00ff,5,[0,4,1,2],false):=mkSlice (w:=0) s21_B s19_B s19_L (by decide+kernel)
theorem s21_s_5:SliceProp true s21_R s21_T (0xf000f000f000f000,3,[4,1,0],true):=mkSlice (w:=12) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_6:SliceProp true s21_R s21_T (0xaaaa0000aaaa0000,3,[3,2,1],true):=mkSlice (w:=17) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_7:SliceProp true s21_R s21_T (0xffff0000ffff,4,[0,3,2,1],false):=mkSlice (w:=0) s21_B s20_B s20_L (by decide+kernel)
theorem s21_s_8:SliceProp true s21_R s21_T (0x333300003333,3,[3,0,2],false):=mkSlice (w:=0) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_9:SliceProp true s21_R s21_T (0x1111111111111111,5,[2,3,4],false):=mkSlice (w:=0) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_10:SliceProp true s21_R s21_T (0xcccc0000cccc0000,3,[3,2,0],true):=mkSlice (w:=18) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_11:SliceProp true s21_R s21_T (0xcccccccccccccccc,7,[0,2,4,3],false):=mkSlice (w:=2) s21_B s14_B s14_L (by decide+kernel)
theorem s21_s_12:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,6,[4,3,2,1],true):=mkSlice (w:=1) s21_B s16_B s16_L (by decide+kernel)
theorem s21_s_13:SliceProp true s21_R s21_T (0x3333333333333333,6,[0,3,2,4],false):=mkSlice (w:=0) s21_B s17_B s17_L (by decide+kernel)
theorem s21_s_14:SliceProp true s21_R s21_T (0x5555555555555555,6,[4,2,3,1],false):=mkSlice (w:=0) s21_B s15_B s15_L (by decide+kernel)
theorem s21_s_15:SliceProp true s21_R s21_T (0x8888888888888888,5,[3,4,2],true):=mkSlice (w:=3) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_16:SliceProp true s21_R s21_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_17:SliceProp true s21_R s21_T (0x303030303030303,3,[0,4,3],false):=mkSlice (w:=0) s21_B s6_B s6_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xcc00cc00cc00cc,4,[0,4,2],false),(0xff00ff00ff00ff00,5,[0,2,1,4],false),(0xc0c0c0c0c0c0c0c,3,[0,4,3],false),(0xff00ff00ff00ff,5,[0,4,1,2],false),(0xf000f000f000f000,3,[4,1,0],true),(0xaaaa0000aaaa0000,3,[3,2,1],true),(0xffff0000ffff,4,[0,3,2,1],false),(0x333300003333,3,[3,0,2],false),(0x1111111111111111,5,[2,3,4],false),(0xcccc0000cccc0000,3,[3,2,0],true),(0xcccccccccccccccc,7,[0,2,4,3],false),(0xaaaaaaaaaaaaaaaa,6,[4,3,2,1],true),(0x3333333333333333,6,[0,3,2,4],false),(0x5555555555555555,6,[4,2,3,1],false),(0x8888888888888888,5,[3,4,2],true),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0x303030303030303,3,[0,4,3],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
 · exact s21_s_3
 · exact s21_s_4
 · exact s21_s_5
 · exact s21_s_6
 · exact s21_s_7
 · exact s21_s_8
 · exact s21_s_9
 · exact s21_s_10
 · exact s21_s_11
 · exact s21_s_12
 · exact s21_s_13
 · exact s21_s_14
 · exact s21_s_15
 · exact s21_s_16
 · exact s21_s_17
def s21_C:=uC [0x4148708984020e09110041820e43824c4010608210c08221c206438200860c9082a0b10221c2084384188704110c10721820043820c870c310d1131864161004384008601102032220882c6148680f0160380680c10721630a42c414858c510b1862163144006248588210b1062160280480800e018028040060080080032,0x40487009883a0e08121c02620c83824c4010708884020e06]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[1,3,9,11,12,13,15,16,17,18,19,23,31],[0,2,4,5,6,7,8,10,14,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,0x200,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000,0x80000000]
def s21_QM:List Nat:=[1,4,16,32,64,0x80,0x100,0x400,0x4000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s21_C16:=toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 56 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (65540,9) else (65536,9)) else (73,8)) else (bif bt v 7 then (72,8) else (71,8))) else (bif bt v 6 then (25,7) else (4,7))) else (bif bt v 5 then (65539,6) else (65538,6))) else (bif bt v 4 then (bif bt v 5 then (23,6) else (17,6)) else (bif bt v 5 then (12,6) else (11,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (7,6) else (6,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (10,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (9,5) else (8,5)) else (bif bt v 4 then (5,5) else (3,5))) else (bif bt v 3 then (65537,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (1,3)) else (0,2)))
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 2 [0x1b39702ef67]
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nx:=[]) (s21h 0 59 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl (by decide+kernel)
def s21_x_4:=toC256 s21_d_4
def s21_d_5:=s21s 15 [0x23c524001de15eb8643fe037ad6903a408597a048ec22567692b207166ad07a7b]
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nx:=s21_x_4) (s21h 16 59 [0x9743b45a1d7689e3457]) s21_cfg s21_l_4 rfl (by decide+kernel)
def s21_x_5:=toC256 s21_d_5
abbrev s21L6:=LevelN true s21_T 6
theorem s21g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s21_T 5 56 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s21_PM s21_QM s21_C16 s21_x_5 Wp hs=true):s21L6 Wp:=levelStep_fast (nx:=s21_x_5) hs s21_cfg s21_l_5 rfl h
def s21d6_0:=s21s 32 [0x702f1039041032fc4265bb8fbd35a5fb4fbeb1fd30c4dc31457ac0607e38b2bd90402c0b83f24410a052bc3147e1f8a4208190720c44c859147a7b]
set_option maxHeartbeats 0 in
theorem s21l6_0:s21L6 s21d6_0:=s21g6 (s21h 310 59 [0xcb63829a3340c579d8874599a2ff4608e88234fa13115050da3b28830f7345fe8c2aaf1b5dae79f442f46a08d72ede54072a4c5fe8c6bc8820d14a5ff0443cfd681e0a146046f40f0479d2e68e973b86a6ca2774e97020f223c8fa4cd9ef0e6329b028e89d1ebc2a0fb504e8f0a2a24f92d40793a1c2d9048790504e7f0b9e34,0xbc476f0650e22d9eead8e120c170facc42189e18b8835d04313c0884c426908db6f2a9b34c73a6470ea35b4d86d3b0989323a64708]) (by decide+kernel)
def s21d6_1:=s21s 13 [0x991f8a20af08f1e07e1872bc224121040a41cbf48b78491062fcf2f]
set_option maxHeartbeats 0 in
theorem s21l6_1:s21L6 s21d6_1:=s21g6 (s21h 104 68 [0xcf1a223f4685c7f2fd0fe08a2abc3e8bfd10fffe22a21f16ebc6897e2a9fb410e30fb4cf9aaa47c54fd1188b098dd94008cff14d6c93a37a111d4632]) (by decide+kernel)
def s21_d_6:=(s21d6_0++s21d6_1)
theorem s21_l_6:s21L6 s21_d_6:=(LA s21l6_0 s21l6_1)
def s21_x_6:=toC256 s21_d_6
def s21_d_7:=s21s 13 [0xa04006038240300809814058120a0ffd3b]
set_option maxHeartbeats 0 in
theorem s21_l_7:LevelN true s21_T 7 s21_d_7:=levelStep_fast (nx:=s21_x_6) (s21h 340 59 [0xe45674ef0a4fc7f20eb9c26e7e2a91567b266c9b7370af37eb7c24dd25647b6f64a62206226371175a831132c63cc9bc12ca58a6abec83a5b23949e2ecb73fd20782817e3981608cf0c7097cde502416a38dd310498aa6ca2967636c20c22ca561510b70c31413e23b72f8a1869409b0ab2af3404f029b10338dc95ad6a441a7,0x19a1e687545852e123c50335ee1ee4294f0f30ff291266ccfe49909e75c62b2097cdcec66154b7b932b844bc34f23d1f6f503c5d6a9d4f1350e733197d20a2ca4f1ae798968ca64ac378a166b2ca56a38ecaa91852b097cd]) s21_cfg s21_l_6 rfl (by decide+kernel)
def s21_x_7:=toC256 s21_d_7
def s21_d_8:=s21s 1 [0xff]
theorem s21_l_8:LevelN true s21_T 8 s21_d_8:=levelStep_fast (nx:=s21_x_7) (s21h 12 59 [0x5ad6b5ad0e963cde7]) s21_cfg s21_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L:LowN true s21_R s21_T 9:=lowSearch s21_B s21_l_8 (by decide+kernel)

def s22_T:Nat:=0xaefcaefcaefcaefc
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s22_B s6_B s6_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s22_B s5_B s5_L (by decide+kernel)
def s22_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def s22_QM:List Nat:=[1,2,0x100,0x1000,0x4000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 2 31 32 0x4210842108421 0x7fffffffffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65541,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 2 [0x7c6c54dd]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 5 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
def s22_x_3:=toC256 s22_d_3
def s22_d_4:=s22s 1 [0x7f]
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nx:=s22_x_3) (s22h 2 5 [25]) s22_cfg s22_l_3 rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 5:=lowSearch s22_B s22_l_4 (by decide+kernel)

def s23_T:Nat:=0xac80ac80ac80ac8
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,3,[1,3,2],false):=mkSlice (w:=1) s23_B s6_B s6_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s23_B s6_B s6_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,3,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,64,0x80,0x200,0x800]
def s23_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 2 [0x346cba5d]
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nx:=[]) (s23h 0 5 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl (by decide+kernel)
def s23_x_3:=toC256 s23_d_3
def s23_d_4:=s23s 1 [0x7f]
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nx:=s23_x_3) (s23h 3 5 [22]) s23_cfg s23_l_3 rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 5:=lowSearch s23_B s23_l_4 (by decide+kernel)

def s24_T:Nat:=0x88a088a088a088a0
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
def s24_Z:List SliceD:=[]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=fun _ h=>by cases h
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide+kernel)
def s24_PM:List Nat:=[32,0x80,0x800,0x8000]
def s24_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s24_C16:=toC16 s24_t.cuts
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [0x7f]
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nx:=[]) (s24h 0 3 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl (by decide+kernel)
theorem s24_L:LowN true s24_R s24_T 4:=lowSearch s24_B s24_l_3 (by decide+kernel)

def s25_T:Nat:=0x8afa8afa8afa8afa
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x8000]
def s25_QM:List Nat:=[1,4,0x100,0x400,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [0x7f]
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nx:=[]) (s25h 0 3 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 4:=lowSearch s25_B s25_l_3 (by decide+kernel)

def s26_T:Nat:=0x88aaf8a088aaf8a0
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,1,17)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xcccc0000cccc,4,[0,2,3],false):=mkSlice (w:=2) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0xa0a0a0a0a0a0a0a,3,[1,4,3],false):=mkSlice (w:=1) s26_B s5_B s5_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false):=mkSlice (w:=0) s26_B s24_B s24_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s26_B s23_B s23_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,5,[1,2,4,3],false):=mkSlice (w:=1) s26_B s22_B s22_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s26_B s3_B s3_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0x2222222222222222,3,[2,4,3],false):=mkSlice (w:=1) s26_B s6_B s6_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xcccc0000cccc,4,[0,2,3],false),(0xa0a0a0a0a0a0a0a,3,[1,4,3],false),(0x3030303030303030,3,[0,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,4,3],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0x2222222222222222,3,[2,4,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s26_s_0
 · exact s26_s_1
 · exact s26_s_2
 · exact s26_s_3
 · exact s26_s_4
 · exact s26_s_5
 · exact s26_s_6
 · exact s26_s_7
 · exact s26_s_8
def s26_C:=uC [0x10441c44c2010388310719110640e20a20881c4442010388390719110740e20641c2008388210710520c3064180408010710520e2044146188288110700e01802804006008008001b]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[5,7,11,12,13,14,15,17,19,21,23,27,31],[0,1,2,3,4,6,8,9,10,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[32,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s26_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s26_C16:=toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 27 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (65540,8) else (57,8)) else (bif bt v 7 then (56,8) else (55,8))) else (bif bt v 6 then (65538,7) else (69,7))) else (bif bt v 5 then (bif bt v 6 then (68,7) else (67,7)) else (bif bt v 6 then (64,7) else (62,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (59,7) else (49,7)) else (bif bt v 6 then (34,7) else (33,7))) else (bif bt v 5 then (bif bt v 6 then (32,7) else (31,7)) else (bif bt v 6 then (30,7) else (13,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65539,6) else (12,6)) else (bif bt v 5 then (9,6) else (8,6))) else (bif bt v 4 then (65536,5) else (2,5)))) else (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s26s:=Packed.states g_in5 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_2:=s26s 1 [0x327e8c3e]
theorem s26_l_2:LevelN true s26_T 2 s26_d_2:=levelStep_fast (nx:=[]) (s26h 0 30 [0]) s26_cfg (LevelN_nil true s26_T 1) rfl (by decide+kernel)
def s26_x_2:=toC256 s26_d_2
def s26_d_3:=s26s 9 [0x193fd834fd18b10ad0dea0b934b04830c316080427a41380430c5042a207c3]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=s26_x_2) (s26h 2 30 [0x23e]) s26_cfg s26_l_2 rfl (by decide+kernel)
def s26_x_3:=toC256 s26_d_3
abbrev s26L4:=LevelN true s26_T 4
theorem s26g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 3 27 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s26_PM s26_QM s26_C16 s26_x_3 Wp hs=true):s26L4 Wp:=levelStep_fast (nx:=s26_x_3) hs s26_cfg s26_l_3 rfl h
def s26d4_0:=s26s 32 [0x63991e87620832681823631041b5a33183aac9953b04ac615c9a5822b0c3141027a40f838c50140840b42e18628202103e0e10a3117086d69c9823945cda412e426c3b0c3181069906066a463040213d3e6241032ac620839aa13d79]
set_option maxHeartbeats 0 in
theorem s26l4_0:s26L4 s26d4_0:=s26g4 (s26h 16 30 [0xaf5f4be72e9f3c7ce5f63a7dd5]) (by decide+kernel)
def s26d4_1:=s26s 16 [0x60f364f122f09911470c2fac9a7f8c46679421c103e0e7862044240c2305905104204bb60dc330187d3]
set_option maxHeartbeats 0 in
theorem s26l4_1:s26L4 s26d4_1:=s26g4 (s26h 5 36 [0x5d5de]) (by decide+kernel)
def s26_d_4:=(s26d4_0++s26d4_1)
theorem s26_l_4:s26L4 s26_d_4:=(LA s26l4_0 s26l4_1)
def s26_x_4:=toC256 s26_d_4
abbrev s26L5:=LevelN true s26_T 5
theorem s26g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 4 27 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s26_PM s26_QM s26_C16 s26_x_4 Wp hs=true):s26L5 Wp:=levelStep_fast (nx:=s26_x_4) hs s26_cfg s26_l_4 rfl h
def s26d5_0:=s26s 32 [0x603aabb2a704d23f208195e31042dd809eaed4042058fdbec4f53b208195e31042dd8045da8180851fc83d8413d4f442145bb02395db7c86f709963f208197631041cc109eae553b]
set_option maxHeartbeats 0 in
theorem s26l5_0:s26L5 s26d5_0:=s26g5 (s26h 101 30 [0x30292e3242c2baa0bcbb95b8dee5055074072c1c540170a8de10a8b0839b383e0e5183244d516be0551722eb1aacedf6641a9429d6e91c1872e774c9c8b85c5]) (by decide+kernel)
def s26d5_1:=s26s 32 [0x70b7205710a0ab73c1c0fc817c40c4ba828fca0c5bbbe6037e8fc42142cb777d00b03f24316f187e2109285bfe1f9040cbb7e631762166591430436b1d904f8c1d557]
set_option maxHeartbeats 0 in
theorem s26l5_1:s26L5 s26d5_1:=s26g5 (s26h 107 53 [0x11a684023cc0469f735753967891f3b407c4837892f5e0214c2f94a7ca178244f40214c0419807f39e020cc36403a9f64f431b1001fcce10ee3c1e1fa7f06d807b3401e4fb3b97e800ea69cbfdfa532a2ec3f1be0]) (by decide+kernel)
def s26d5_2:=s26s 12 [0x3691f902f860f35de21f864bc2488b717d5986189f84220fc41e77]
set_option maxHeartbeats 0 in
theorem s26l5_2:s26L5 s26d5_2:=s26g5 (s26h 47 64 [0x162026cc04c98804d98f6e0264f54890c15e804b98095301266025cd78def060254c6d0093301226d85f11bc423e023cc32]) (by decide+kernel)
def s26_d_5:=(s26d5_0++(s26d5_1++s26d5_2))
theorem s26_l_5:s26L5 s26_d_5:=(LA s26l5_0 (LA s26l5_1 s26l5_2))
def s26_x_5:=toC256 s26_d_5
def s26_d_6:=s26s 17 [0x10018fdf7187efb8805016048283f60763aa04f40405d208e4fc13b]
set_option maxHeartbeats 0 in
theorem s26_l_6:LevelN true s26_T 6 s26_d_6:=levelStep_fast (nx:=s26_x_5) (s26h 280 30 [0x10e1ecd417fe3a98d4bc06611990559ce18dbd8aa62aecd0c8b08b22f62c2f48b7b325a343aa0f448b5d994923c4a20b10333c2b41e0636859441a6d1658691a83a5245810c9c5ad1181d79976a88dd198b54ea8d7ac0af20d692f2723ae177467ce35af5414e448529384658f5784b14ef88d099c2da9069e2637f83356b168,0x15d522511545796e63115420c3b20b900d12b285e101624cb0b7af8f91e2c23425f54d306952d4a]) s26_cfg s26_l_5 rfl (by decide+kernel)
def s26_x_6:=toC256 s26_d_6
def s26_d_7:=s26s 1 [0xff]
theorem s26_l_7:LevelN true s26_T 7 s26_d_7:=levelStep_fast (nx:=s26_x_6) (s26h 19 30 [0x37756dd585b6bc5098b]) s26_cfg s26_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L:LowN true s26_R s26_T 8:=lowSearch s26_B s26_l_7 (by decide+kernel)

def s27_T:Nat:=0xad80ad80ad80ad8
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0x3333333333333333,5,[0,3,2],false):=mkSlice (w:=0) s27_B s0_B s0_L (by decide+kernel)
def s27_Z:List SliceD:=[(0x3333333333333333,5,[0,3,2],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[8,16,64,0x80,0x200,0x800]
def s27_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_5:=s27s 1 [0x7f]
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nx:=[]) (s27h 0 4 [0]) s27_cfg (LevelN_nil true s27_T 4) rfl (by decide+kernel)
theorem s27_L:LowN true s27_R s27_T 6:=lowSearch s27_B s27_l_5 (by decide+kernel)

def s28_T:Nat:=0x2aee2aee2aee2aee
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x800,0x2000]
def s28_QM:List Nat:=[1,16,0x100,0x400,0x1000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [0x7f]
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nx:=[]) (s28h 0 3 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl (by decide+kernel)
theorem s28_L:LowN true s28_R s28_T 4:=lowSearch s28_B s28_l_3 (by decide+kernel)

def s29_T:Nat:=0x80aadd8880aadd88
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,27,31),(3,0,8),(4,1,17)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xaaaaaaaaaaaaaaaa,4,[1,2,4,3],false):=mkSlice (w:=1) s29_B s25_B s25_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xa0a0a0a0a0a0a0a,3,[1,4,3],false):=mkSlice (w:=1) s29_B s6_B s6_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0xf0f00000f0f0,3,[1,3,0],false):=mkSlice (w:=4) s29_B s5_B s5_L (by decide+kernel)
theorem s29_s_3:SliceProp true s29_R s29_T (0xff00ff00ff00ff00,4,[4,0,2,1],true):=mkSlice (w:=8) s29_B s28_B s28_L (by decide+kernel)
theorem s29_s_4:SliceProp true s29_R s29_T (0x3030303030303030,5,[0,4,3],false):=mkSlice (w:=4) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_5:SliceProp true s29_R s29_T (0xf000f000f000f000,3,[4,0,1],true):=mkSlice (w:=12) s29_B s6_B s6_L (by decide+kernel)
theorem s29_s_6:SliceProp true s29_R s29_T (0x303030303030303,5,[0,4,3],false):=mkSlice (w:=0) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_7:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false):=mkSlice (w:=0) s29_B s27_B s27_L (by decide+kernel)
theorem s29_s_8:SliceProp true s29_R s29_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false):=mkSlice (w:=2) s29_B s6_B s6_L (by decide+kernel)
theorem s29_s_9:SliceProp true s29_R s29_T (0xf0f00000f0f,3,[1,3,0],false):=mkSlice (w:=0) s29_B s5_B s5_L (by decide+kernel)
theorem s29_s_10:SliceProp true s29_R s29_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s29_B s25_B s25_L (by decide+kernel)
theorem s29_s_11:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s29_B s4_B s4_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,4,3],false),(0xa0a0a0a0a0a0a0a,3,[1,4,3],false),(0xf0f00000f0f0,3,[1,3,0],false),(0xff00ff00ff00ff00,4,[4,0,2,1],true),(0x3030303030303030,5,[0,4,3],false),(0xf000f000f000f000,3,[4,0,1],true),(0x303030303030303,5,[0,4,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0xf0f00000f0f,3,[1,3,0],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
 · exact s29_s_3
 · exact s29_s_4
 · exact s29_s_5
 · exact s29_s_6
 · exact s29_s_7
 · exact s29_s_8
 · exact s29_s_9
 · exact s29_s_10
 · exact s29_s_11
def s29_C:=uC [0xc888020b00f10440801820a81043c209020c110b18a21622230481c434209020c110718920e31441c4008588010711318241602844c6090384010410020820a410204820831040121044100408390408120c20841040c8208110600e018028040060080080025]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[3,7,8,10,11,12,14,15,17,19,21,23,31],[0,1,2,4,5,6,9,13,16,18,20,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[8,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x80000000]
def s29_QM:List Nat:=[1,2,4,16,32,64,0x200,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s29_C16:=toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 37 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (65538,8) else (65536,8)) else (65540,7)) else (bif bt v 6 then (48,7) else (16,7))) else (bif bt v 5 then (bif bt v 6 then (12,7) else (9,7)) else (26,6))) else (bif bt v 4 then (bif bt v 5 then (25,6) else (24,6)) else (bif bt v 5 then (18,6) else (10,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (8,6) else (5,6)) else (65541,5)) else (bif bt v 4 then (65539,5) else (6,5)))) else (bif bt v 2 then (bif bt v 3 then (65544,4) else (65537,4)) else (bif bt v 3 then (7,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (1,3)) else (0,2)))
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_4:=s29s 10 [0x1b68ec7151a3dc1408097b818ecda57254e84d2ab70146ff1435b]
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nx:=[]) (s29h 0 40 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl (by decide+kernel)
def s29_x_4:=toC256 s29_d_4
abbrev s29L5:=LevelN true s29_T 5
theorem s29g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s29_T 4 37 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s29_PM s29_QM s29_C16 s29_x_4 Wp hs=true):s29L5 Wp:=levelStep_fast (nx:=s29_x_4) hs s29_cfg s29_l_4 rfl h
def s29d5_0:=s29s 32 [0x2691d5579049f9f78ecaa4827dc3c7e29070a9abcd5cfcfb47627a415e8167eef9519fa7687c47c72bcbac7641030457a8180851f8a4208190720eaa154a09ea04470d470b470947071437b]
set_option maxHeartbeats 0 in
theorem s29l5_0:s29L5 s29d5_0:=s29g5 (s29h 81 40 [0xff5f69f88e6489679ea66f3e0ad4cbe2eeff60a408d0ec0faae9099633baa95924d5321eca64924de9364]) (by decide+kernel)
def s29d5_1:=s29s 15 [0x25e77d01b48c41c44fdef2a13f35b2f3f31d9041c3aa9f7bdbf9538eaa134af]
set_option maxHeartbeats 0 in
theorem s29l5_1:s29L5 s29d5_1:=s29g5 (s29h 54 42 [0x6027c0317fec3f2a865a2755ae90298a6298810ff175659eba06b9f343256b2b]) (by decide+kernel)
def s29_d_5:=(s29d5_0++s29d5_1)
theorem s29_l_5:s29L5 s29_d_5:=(LA s29l5_0 s29l5_1)
def s29_x_5:=toC256 s29_d_5
def s29_d_6:=s29s 13 [0xa040060380c881d503120aa40a9813d023e021f8a1bb]
set_option maxHeartbeats 0 in
theorem s29_l_6:LevelN true s29_T 6 s29_d_6:=levelStep_fast (nx:=s29_x_5) (s29h 254 40 [0xc236dbe8b94f618e1b408521519cc34c873dc0c61a6207132c238ce5413df8987fc6f45182488bc5df660a05b04e6191b746a4727cd7248f0c54298c728db212cc4a06272b90a3103a5798e5b31e6de31b51264386f177598875bb21936a842639361d15b54d3083a9bcc9ed03b3050310656b5b10c63b877662174551bbbaf9,0x4053093a3c20c1c8785dc51022fc7590c5b1dc0a2]) s29_cfg s29_l_5 rfl (by decide+kernel)
def s29_x_6:=toC256 s29_d_6
def s29_d_7:=s29s 1 [0xff]
theorem s29_l_7:LevelN true s29_T 7 s29_d_7:=levelStep_fast (nx:=s29_x_6) (s29h 12 40 [0x375f9bbba2f59]) s29_cfg s29_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L:LowN true s29_R s29_T 8:=lowSearch s29_B s29_l_7 (by decide+kernel)

def s30_T:Nat:=0xaacd8800aacd88
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,1,17)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0x3333333333333333,6,[0,4,2,3],false):=mkSlice (w:=0) s30_B s1_B s1_L (by decide+kernel)
def s30_Z:List SliceD:=[(0x3333333333333333,6,[0,4,2,3],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[3,7,8,10,11,14,15,17,19,21,23],[0,1,2,4,5,6,9,12,13,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[8,0x80,0x100,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000]
def s30_QM:List Nat:=[1,2,4,16,32,64,0x200,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s30_PM s30_QM s30_C16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_6:=s30s 1 [0xff]
theorem s30_l_6:LevelN true s30_T 6 s30_d_6:=levelStep_fast (nx:=[]) (s30h 0 4 [0]) s30_cfg (LevelN_nil true s30_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L:LowN true s30_R s30_T 7:=lowSearch s30_B s30_l_6 (by decide+kernel)

def s31_T:Nat:=0xeefaeefaeefaeefa
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
def s31_Z:List SliceD:=[]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=fun _ h=>by cases h
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide+kernel)
def s31_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s31_QM:List Nat:=[1,4,0x100,0x1000]
def s31_C16:=toC16 s31_t.cuts
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 0 15 16 0x111111111111 0xffffffffffff s31_PM s31_QM s31_C16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_3:=s31s 1 [0x7f]
theorem s31_l_3:LevelN true s31_T 3 s31_d_3:=levelStep_fast (nx:=[]) (s31h 0 3 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl (by decide+kernel)
theorem s31_L:LowN true s31_R s31_T 4:=lowSearch s31_B s31_l_3 (by decide+kernel)

def s32_T:Nat:=0xa8ecffcca8ecffcc
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,20,21),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false):=mkSlice (w:=4) s32_B s22_B s22_L (by decide+kernel)
theorem s32_s_1:SliceProp true s32_R s32_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s32_B s6_B s6_L (by decide+kernel)
theorem s32_s_2:SliceProp true s32_R s32_T (0x2222222222222222,3,[2,3,4],false):=mkSlice (w:=1) s32_B s5_B s5_L (by decide+kernel)
theorem s32_s_3:SliceProp true s32_R s32_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s32_B s31_B s31_L (by decide+kernel)
theorem s32_s_4:SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false):=mkSlice (w:=0) s32_B s25_B s25_L (by decide+kernel)
theorem s32_s_5:SliceProp true s32_R s32_T (0x505050505050505,3,[1,3,4],false):=mkSlice (w:=0) s32_B s6_B s6_L (by decide+kernel)
theorem s32_s_6:SliceProp true s32_R s32_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s32_B s5_B s5_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x5050505050505050,3,[1,3,4],false),(0x2222222222222222,3,[2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false),(0x505050505050505,3,[1,3,4],false),(0x3030303030303030,3,[0,3,4],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s32_s_0
 · exact s32_s_1
 · exact s32_s_2
 · exact s32_s_3
 · exact s32_s_4
 · exact s32_s_5
 · exact s32_s_6
def s32_C:=uC [0x82900183200018028040060080080009]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[2,3,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,27,29,31],[0,1,4,5,16,17,20,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[4,8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x8000000,0x20000000,0x80000000]
def s32_QM:List Nat:=[1,2,16,32,0x10000,0x20000,0x100000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s32_C16:=toC16 s32_t.cuts
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 9 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s32_PM s32_QM s32_C16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65538,5) else (8,5)) else (65544,4)) else (bif bt v 3 then (65539,4) else (7,4))) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s32s:=Packed.states g_in5 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 10 [0x3ec764107264b91f9b884809717a61914d4820e2a94eb89b7]
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nx:=[]) (s32h 2 12 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl (by decide+kernel)
def s32_x_4:=toC256 s32_d_4
def s32_d_5:=s32s 13 [0x50200301c7e98df40a41a0387f40dc6441549e91cb7]
theorem s32_l_5:LevelN true s32_T 5 s32_d_5:=levelStep_fast (nx:=s32_x_4) (s32h 49 12 [0x6bd30371c0d7ae12af3eb8719496abda98b494e3c87e1a]) s32_cfg s32_l_4 rfl (by decide+kernel)
def s32_x_5:=toC256 s32_d_5
def s32_d_6:=s32s 1 [0xff]
theorem s32_l_6:LevelN true s32_T 6 s32_d_6:=levelStep_fast (nx:=s32_x_5) (s32h 23 12 [0x1771de306c364448]) s32_cfg s32_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L:LowN true s32_R s32_T 7:=lowSearch s32_B s32_l_6 (by decide+kernel)

def s33_T:Nat:=0xe8a8e8a8e8a8e8a8
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s33_B s2_B s2_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[8,32,0x80,0x800,0x2000,0x4000,0x8000]
def s33_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000]
def s33_C16:=toC16 s33_t.cuts
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s33_PM s33_QM s33_C16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [0x7f]
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nx:=[]) (s33h 0 4 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl (by decide+kernel)
theorem s33_L:LowN true s33_R s33_T 5:=lowSearch s33_B s33_l_4 (by decide+kernel)

def s34_T:Nat:=0x2fe02fe02fe02fe
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s34_B s6_B s6_L (by decide+kernel)
def s34_Z:List SliceD:=[(0x3333333333333333,3,[0,2,3],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200]
def s34_QM:List Nat:=[1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 0xff 0x100 0x101010101010101 0xffffffffffffffff s34_PM s34_QM s34_C16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_3:=s34s 1 [0x7f]
theorem s34_l_3:LevelN true s34_T 3 s34_d_3:=levelStep_fast (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl (by decide+kernel)
theorem s34_L:LowN true s34_R s34_T 4:=lowSearch s34_B s34_l_3 (by decide+kernel)

def s35_T:Nat:=0x88f088f088f088f0
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s35_B s5_B s5_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s35_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s35_C16:=toC16 s35_t.cuts
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s35_PM s35_QM s35_C16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [0x7f]
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nx:=[]) (s35h 0 4 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl (by decide+kernel)
theorem s35_L:LowN true s35_R s35_T 4:=lowSearch s35_B s35_l_3 (by decide+kernel)

def stop_T:Nat:=0x88ccf8c080cff0c0
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,30,31),(1,4,6),(2,2,6),(3,4,12),(4,0,16),(5,11,43)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[1,5,4,3],false):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0x5050505000000000,3,[1,3,4],false):=mkSlice (w:=36) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[3,5,0,1],true):=mkSlice (w:=16) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xffff00000000,5,[2,1,3,0],false):=mkSlice (w:=32) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0x808080808080808,3,[5,4,3],false):=mkSlice (w:=3) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[1,4,2,5],false):=mkSlice (w:=1) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0x22222222,5,[2,3,4],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[2,1,3,5],false):=mkSlice (w:=1) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0xaaaa00000000,4,[1,2,3],false):=mkSlice (w:=33) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[0,5,4,3],false):=mkSlice (w:=2) stop_B s35_B s35_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0x2222222222222222,6,[2,3,5,4],false):=mkSlice (w:=1) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0xaa00aa,3,[1,4,2],false):=mkSlice (w:=1) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0xa0a00000a0a0000,3,[3,5,1],true):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0x55005500550055,4,[1,4,2,5],false):=mkSlice (w:=0) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xc0c0c0c00000000,3,[0,4,3],false):=mkSlice (w:=34) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xcccccccc00000000,5,[0,2,4,3],false):=mkSlice (w:=34) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0x11111111,5,[2,3,4],false):=mkSlice (w:=0) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0x1111111111111111,6,[2,3,5,4],false):=mkSlice (w:=0) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,2,5,4,3],false):=mkSlice (w:=2) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xffff0000,4,[3,2,0,1],true):=mkSlice (w:=16) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,4,[3,2,5,1],true):=mkSlice (w:=17) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0x550055,3,[1,4,2],false):=mkSlice (w:=0) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0x4444444400000000,3,[2,4,3],false):=mkSlice (w:=34) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0x55555555,6,[2,1,4,3],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xf0f0f0f0,4,[1,0,3,4],false):=mkSlice (w:=4) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0x50505050,3,[1,3,4],false):=mkSlice (w:=4) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0x5555555500000000,5,[1,2,3,4],false):=mkSlice (w:=32) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,9,[1,2,5,3,4],false):=mkSlice (w:=1) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,2,3,4],false):=mkSlice (w:=33) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xffffffff00000000,8,[1,0,2,3,4],false):=mkSlice (w:=32) stop_B s26_B s26_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0xffffffff,8,[2,1,0,4,3],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xaaaa0000,3,[3,2,1],true):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0x5555555555555555,7,[2,1,5,4,3],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0x44444444,3,[2,4,3],false):=mkSlice (w:=2) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0xcccccccc,4,[2,0,4,3],false):=mkSlice (w:=2) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0x5a5a5a5a5a5a5a5a,9,[1,5,0,4,3],false):=mkSliceEq (w:=0) (vi:=0) (vj:=2) (ng:=true) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0xffffffff0000,9,[1,0,2,3,4],false):=mkSliceEq (w:=0) (vi:=4) (vj:=5) (ng:=true) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0xaaaaaaaa,6,[2,1,4,3],false):=mkSlice (w:=1) stop_B s4_B s4_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a,5,[1,5,4,3],false),(0x5050505000000000,3,[1,3,4],false),(0xf0f00000f0f0000,4,[3,5,0,1],true),(0xffff00000000,5,[2,1,3,0],false),(0x808080808080808,3,[5,4,3],false),(0xaa00aa00aa00aa,4,[1,4,2,5],false),(0x22222222,5,[2,3,4],false),(0xaaaa0000aaaa,5,[2,1,3,5],false),(0xaaaa00000000,4,[1,2,3],false),(0xc0c0c0c0c0c0c0c,4,[0,5,4,3],false),(0x2222222222222222,6,[2,3,5,4],false),(0xaa00aa,3,[1,4,2],false),(0xa0a00000a0a0000,3,[3,5,1],true),(0x55005500550055,4,[1,4,2,5],false),(0xc0c0c0c00000000,3,[0,4,3],false),(0xcccccccc00000000,5,[0,2,4,3],false),(0x11111111,5,[2,3,4],false),(0x1111111111111111,6,[2,3,5,4],false),(0xcccccccccccccccc,7,[0,2,5,4,3],false),(0xffff0000,4,[3,2,0,1],true),(0xaaaa0000aaaa0000,4,[3,2,5,1],true),(0x550055,3,[1,4,2],false),(0x4444444400000000,3,[2,4,3],false),(0x55555555,6,[2,1,4,3],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0x50505050,3,[1,3,4],false),(0x5555555500000000,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,9,[1,2,5,3,4],false),(0xaaaaaaaa00000000,6,[1,2,3,4],false),(0xffffffff00000000,8,[1,0,2,3,4],false),(0xffffffff,8,[2,1,0,4,3],false),(0xaaaa0000,3,[3,2,1],true),(0x5555555555555555,7,[2,1,5,4,3],false),(0x44444444,3,[2,4,3],false),(0xcccccccc,4,[2,0,4,3],false),(0x5a5a5a5a5a5a5a5a,9,[1,5,0,4,3],false),(0xffffffff0000,9,[1,0,2,3,4],false),(0xaaaaaaaa,6,[2,1,4,3],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
def stop_C:=uC [0xc884120a08022040e4488308908311018722241c4486148910691210322031445c60c8881a2052240640c04191008022220e4400b8c011118622210644461c8508091018922e3084440b0c091118222220444062880015028102440208880829100260480881001e0380680c0160280480800e018028040060080080039,0x32a4068788288e84110a19720343c30641a86c8248e8c210a21518643620045c8348e90a8c2a1b19720742432210484485462d0e846080a1019520742432610482864c20d0508391203830e448614850c090a10222e3221068286588150d84090a10422011c2028404008810a8c3a1b20f22421a1068404148790011223,0x6048f10711e19308242222630485c80c8f0c310a19420943a40041c8488348290e90091e19520244042c30a86c8388e88784120619520443632c41287481883d0d8c591d09118042232e4048786248e90691e21518a43a07c4148304190a10d08240c3044288388d8cb84021d19520643642e30e86c2008500b0c2a1b22,0x10111e19720643621e1068186548090f0cb90122020322441241c87410882902a1b08108042230c30e8448348310d8888c121708220c4184788308150d8c010a21618143c40c41a86ca6c8308158d8ca903a1b20d23632840a86c83c8f0c411d20d2044363261068448348390d90011e18323c42e30c86c6108290e8c311a21,0xc3c8546198d8c28c3a1b20720e4361004744148188358d8c091b18223a30646c6108d84010521d20908043a4123088748342010e906882a1b18318543630c46cc5c6146118d8cb90521d03a41846cc5c8348318d90791b10720c3084748346110e90a8c221b03c30a46c6088f0c28c221b18a23a08885861d0d8ca90521d22,0x9520e43632e40e86c6048310f0c1882a1b18718643630047485c6150d88110601118442230c41e86c4146050d90211b09520e42430e46c81c8d90291b20623612a41886c654821118c190a18023c40447460c83d0d8c310621b1851054361263008448548306158d88b106a1b20f18443612c41a86c65c8110d84a907a1b20,0x20f10743662e41a408c6c46085461d8d8ca901a1b1851814364004188482008390e906883a1b01620d43640c20a86cc5c6246218e8828c3a1b18510743642a310874a648286118e8c210721d20d18743642a30686c4508350d81b20e20f4362044742344010314c106882b1b21518243c02430a8444148390d907102a1b1c,0x10a841a1b10720743640a20e86c8582050d9068c2a1b09520343642c30286c65c20d0d906147902b1b21518043c32e40686cc5c83441d8d8080c2a1119608143610646c80c8d8cb100a1b01718443a12a30686c2006090e8ca841a1b18520c43623442a30ec6c6508050d90091b19408143610246c6148390d88290a8c3b1b1d,0x1a2088180548190d8c190f18418a43a41e30286c85460d0f1078c2a1b21418543642c3128748646286118e9078c3a1b10721518763662e41a008c7482465c0118e88090620f215187636536320302c788308546198d84a106a1d1050814364124148744148050d88390721b20c10743602a41e86c0546190d8838c3a1b1b,0x21a10681883c8546198d9048c121d19520243a41c30487841c85c61d8d88391b31710518363642e42a30ec6c4008e947882902b1b18320743632e41088ce1446085461e0d8c58c521d10523641a30286c60c8150d8c48c421d2082463103088742588050d907147902b1b09618143612e4148740546150d907082902b1b1b,0x1420943a30a10286c8342050d9048c021d30321518763630a40686cc504148058d80b102a1b18220a43a30a40286c60461d0d98b8c88c031e19720243a43e62e30a30906ce6c8548306160d8c090621b30321518563643a62e30a30906c60865c0118e8c2902a1b28c10520563630240e86c8146050d8ca100a1e18,0xc108348298e94d9070c2b1b20f08343640230e86c8506050f0c090721b08f10040c3063048448348286118e90690500231d19510043a32e2008748546010e8c490521d18b20a43a02841a87460c61d0d90690721d19720043c41a3008784148146058d90c8c38c2b1b20f08143602a41c86c05461d0d80a106a1e1a,0x31420d08163641e328102c6cc5c61480d8d8cc84a901b1b31718518363653241e106c6c8388240118e90a88021d20e20918463a53030a402c6c2048390d8c38c320a20c08143641810686c6008390f10512318320f43c20a40a306c6c85405461d8d94c9078c231b20918a43a43230e406c6c8142050d9048c421d18,0x8120743642a31489086c61c6058d88191c28c10520163620a40a30ac6ca3c8288258e90a8c5a2429b18520163641848c20c83147907104b1d20921518a63a43630e30ac6ca3c41c8158d8829438c0b1b21701518763643230e302c6c66c8288258e9018c3a1b18020a43a41202e308c7461481d0d94d907840b1b18,0x19921608163631441888c8246080118e84c8cb901b1b21620f18563661e40a30ac6cc3c85420d8d8800c5a1d29319018163c13241e20ec6c0486150510a8c121d21918708163602630884426483c8398d90684022408118743660a41820ec6c2088f04084020a10020943a60a518402c6c6504142058d8c590a8c531d18,0x20f19608163602e41e87883425c8298e8c092528f10520163662e40a306c6c85c60d0d84c9078c331b20d19520a63a1243028284646582058d90d8c3840b1b20e246418306878414a0c8158d9028c3a1b10520508163641242a304c741190c8c58c531d21d31718918883a42a31488c6584142058d98a1028c0b1b18,0x31448d00ce1446085461e8d8480c0a0a30720d20c63632e10286c83465c8298e983940906b1b19110743841442a316c74a6c8382058d88a8c1a1b28c20e20963a62a418106c6cc588302058d94d8c3900b1b21918b10063a42c30686c41486461c6160d9050cb80231d29918720363642a30286c86465c8118d88188121017,0xc1c8346158d9438c3900b1b18519720363622e40688c81ca1c6058d9050c100231d20d19700463a30a32a406c6cc308146158d88392330020d20a63a2044688388090f1068c222410710642041402e308c7405c8390f10510a8c031d08108040c20e31488c83c9188192301720c43c40041c8788349188111c1a,0x42c312890e5c41481460e0d90a8c122419618708163632c43630e10306c85c8586158d84c947900b1b08220e43c73642a42830b06c8548506158d8c40c222409920f08363632c30a102c6c6542050d8c412320c20243c01820a818c3c81461d8d90a1068c2b1b09920f18563632e41488c4148e10b1078c0b1b17,0x29919200763c41a02a40cc6c8342090f0ca0c2840b1b30719520363641810487883041c8158d90790b040b1b10518718563620e41c88c61c65480d8d88390622301718b44841831088c1210780a90331b21918a18464841832c102c6c85c40d119038c3a1b314105205181836320114314c8c41481461d8d90284a8c1b1b18,0x21618043c50e30a302c6c61c6146058d84b100a1e2190961836360283128906008350e9079070c2b1b08123841842a106c6c27483c8386160d9070c121d31f21420d185836432316008c9006c8380118e8cd00a90331b21720e18563630e41c86c8542050d98b9068c3b1b10324a20a42e30ec6c20883d0f04c907840b1b18,0x10c8c58c232401720e43a02e41c89061425480d8d88391c30c10520518583653630e302c6c83485c61d8d88b141906b1b20d18718563643653630e30306c45485460d8d88091c0d]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[6,7,12,13,14,15,16,17,18,19,22,23,31,38,39,43,44,45,46,47,50,51,54,55,59,63],[0,1,2,3,4,5,8,9,10,11,20,21,24,25,26,27,28,29,30,32,33,34,35,36,37,40,41,42,48,49,52,53,56,57,58,60,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[64,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x80000000,0x4000000000,0x8000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x800000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 615 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (79,11) else (77,11)) else (bif bt v 10 then (65,11) else (61,11))) else (bif bt v 9 then (75,10) else (71,10))) else (bif bt v 8 then (bif bt v 9 then (70,10) else (66,10)) else (bif bt v 9 then (64,10) else (63,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (62,10) else (58,10)) else (bif bt v 9 then (57,10) else (56,10))) else (bif bt v 8 then (bif bt v 9 then (54,10) else (52,10)) else (bif bt v 9 then (51,10) else (46,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (42,10) else (39,10)) else (bif bt v 9 then (38,10) else (37,10))) else (bif bt v 8 then (bif bt v 9 then (35,10) else (33,10)) else (69,9))) else (bif bt v 7 then (bif bt v 8 then (59,9) else (53,9)) else (bif bt v 8 then (49,9) else (47,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (45,9) else (44,9)) else (bif bt v 8 then (41,9) else (40,9))) else (bif bt v 7 then (bif bt v 8 then (36,9) else (34,9)) else (bif bt v 8 then (31,9) else (30,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (29,9) else (25,9)) else (bif bt v 8 then (23,9) else (19,9))) else (bif bt v 7 then (65540,8) else (65538,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (32,8) else (28,8)) else (bif bt v 7 then (27,8) else (26,8))) else (bif bt v 6 then (bif bt v 7 then (24,8) else (22,8)) else (bif bt v 7 then (21,8) else (20,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (18,8) else (17,8)) else (bif bt v 7 then (4,8) else (3,8))) else (bif bt v 6 then (65539,7) else (16,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (15,7) else (14,7)) else (bif bt v 6 then (13,7) else (12,7))) else (bif bt v 5 then (bif bt v 6 then (11,7) else (9,7)) else (bif bt v 6 then (7,7) else (5,7)))) else (bif bt v 4 then (bif bt v 5 then (65544,6) else (10,6)) else (bif bt v 5 then (8,6) else (6,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65541,5)) else (bif bt v 4 then (65537,5) else (2,5))) else (bif bt v 3 then (65543,4) else (1,4)))) else (bif bt v 1 then (65536,2) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_2:=stops 2 [0x32838c3e12b51e3e]
theorem stop_l_2:LevelN true stop_T 2 stop_d_2:=levelStep_fast (nx:=[]) (stoph 0 618 [0]) stop_cfg (LevelN_nil true stop_T 1) rfl (by decide+kernel)
def stop_x_2:=toC256 stop_d_2
def stop_d_3:=stops 32 [0x141c2a431788e18c4e0171b5c85544c70509b8ca1500a22c221ba1171f02ad18c1570950b13c30f80aa1e0988b8b8955ca1633c885002c2b8fc1e107055a31c054358444206b80ae191940861f2003c68fc022256a3e115c8544285b057154115091462a1242a32e293003921727008c410556b1]
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nx:=stop_x_2) (stoph 4 618 [0x1b58f5]) stop_cfg stop_l_2 rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 615 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nx:=stop_x_3) hs stop_cfg stop_l_3 rfl h
def stopd4_0:=stops 32 [0x48875a3926d36f4207848a3520d426b0eb4591024241a7c150022aa8f808381227cc5c943d51546a35ac1d718a0a5000c32e7c2ae4679695090ba0242e3e151012281a809030fd0229a4801974b138b99244551620041c1d2178095583918a002198b2440acb90a72e3e8e3a1d6f1]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 20 618 [0x1eeac1b5068b41a0d26d41a2d06d41b5068b7df3]) (by decide+kernel)
def stopd4_1:=stops 32 [0x40bcb838b9c081555910009474f855e26e47294d542d1c9c968a60652a12255e30f8620152e3e0418398a36c51962aa2ec2af605ca84053b1895794652b10c21d2455eaa424525155a1c8489a6252a187c0244d242253312ab54b9]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 17 618 [0x1509c63584e504e56b09cad6138c1385ac06d41b5]) (by decide+kernel)
def stopd4_2:=stops 32 [0x14e0604e228223158b6e656a187c18805c68f90dcdc3717113ce3872120e0e04d22210454c4f2a53850a401e347f00889408627044f3248011a8d27046d32b32958c30a94c26f64c2094c3224a699250137823e199484de17e8948e56246b9]
set_option maxHeartbeats 0 in
theorem stopl4_2:stopL4 stopd4_2:=stopg4 (stoph 15 627 [0x1355aad26ebcc5b5068345b5168373]) (by decide+kernel)
def stopd4_3:=stops 32 [0x6a5cc151631430f8800689a9381458d724d10e5a83537b6811bcb88a90b104d7240352953c53440b1a4542e5a0014ed22b94920040b08e04bc0130ca840893a1a800ad047c2aa3e23900f0d104e80956b10359484cb1e026621ea872085103f0909b272112cdc6626eee1baca0431391]
set_option maxHeartbeats 0 in
theorem stopl4_3:stopL4 stopd4_3:=stopg4 (stoph 19 633 [0x23936a6dd79eb86c7ac7a8345a6d06d45b5]) (by decide+kernel)
def stopd4_4:=stops 32 [0x7881129b9352ad25a298198a52c52762a22e162cc5cbc621a8074b8f82a798e192905081cc54f2380b1416807478fc0a202c58aa928c46ab10c2324402742c5a301bae861f00b1689080dd747c62f09c51543291a40076571f00810da8f95]
set_option maxHeartbeats 0 in
theorem stopl4_4:stopL4 stopd4_4:=stopg4 (stoph 14 618 [0x1414140dac2828281b585010503470a0206d41b5]) (by decide+kernel)
def stopd4_5:=stops 32 [0x5c25e51e187c07bcc093495007182e4e0318820bcd0cc2a5438008d5c7c02044058ab988c4355c92a003420874e028e4173c7c92a225643f5882ac2ae1608b8f1f2140380873e128409862a35e38a83a6021d855c325301aea1540e1a140056b05437450c3f000d171f8081c1ba7d000e045c9c0a132162b5]
set_option maxHeartbeats 0 in
theorem stopl4_5:stopL4 stopd4_5:=stopg4 (stoph 14 620 [0x4ed04eb0375bb8509050b6b0a120a0e0a0ed6141d5]) (by decide+kernel)
def stopd4_6:=stops 32 [0x14cd8ab9ba1727550e014c58aa87a1752f6296b150f7606cb131456068a800eeae3e1510e6a86a332c1db60e4e6a5400b0ae3e03860a12f73e0d0815134171c152b6130817336151c152635e5ee91a60bd4704f826b94002b631f0a86ea170012ab8f82af083055a3183a869171129034f87]
set_option maxHeartbeats 0 in
theorem stopl4_6:stopL4 stopd4_6:=stopg4 (stoph 10 631 [0x4ff050f3bd4286828680a0ecf3]) (by decide+kernel)
def stopd4_7:=stops 12 [0x7054dd0da0c9390c386c52103e0bc4f8250c41e3867e114194950812f16418bdda14285ce461f0c4008cae3e0aa9a8a187c07003beb8f95]
set_option maxHeartbeats 0 in
theorem stopl4_7:stopL4 stopd4_7:=stopg4 (stoph 4 648 [0x16d41b5]) (by decide+kernel)
def stop_d_4:=(((stopd4_0++stopd4_1)++(stopd4_2++stopd4_3))++((stopd4_4++stopd4_5)++(stopd4_6++stopd4_7)))
theorem stop_l_4:stopL4 stop_d_4:=(LA (LA (LA stopl4_0 stopl4_1) (LA stopl4_2 stopl4_3)) (LA (LA stopl4_4 stopl4_5) (LA stopl4_6 stopl4_7)))
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 615 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 32 [0x1e6691ce9200438c530a74964c41216c9c12940a40cbc804e5220c4108990b2125e54ed397474745474320eb7414f2e7eaeb9eaf2e7609083a24e8d4290a7219280da9174904534d41b0c940f8aba48221aed]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 36 618 [0x1516e64d36a37dd5ab16936bef557ef557eeafdeb9fbabf757d5fbe62bf71bff7]) (by decide+kernel)
def stopd5_1:=stops 32 [0x12382eae186ea0f87d00cccca41f1d53f0fa79a68063a4eed64734dcc8241f1d53d1f4520e5b4027a5f685f2aee64f5922012945d14f48d6a0eba3c8a6803548e48e053a48018e631242e93832e811590f9]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 15 627 [0x318bb09de2684ef04ed542778da13ac13b413ad5]) (by decide+kernel)
def stopd5_2:=stops 32 [0x1d7c08f64405b54543e84cc856a006b501172103ae2f40480893e6ae923e8d6a0eba2e8a680067150a19030f8d45206575ed5d7a0063350b319743d90562ba4f3b55043e9060e3cd3570ae9070748595002151f1aa61ad448c884c3aedd]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 36 632 [0xb49b526d41aad1690da8b55b516835da6d16999cf66bf531c3fea6f6c5acdcd9b5]) (by decide+kernel)
def stopd5_3:=stops 32 [0x3ae835a82525e8b2875a390914f44a4ed10d0eb4790081ea8f8d49b443501225e8a3875af2e9e3e890a10a352110eb47934d644106b2aba6989ad51a3e2c8821156af3a24241a8f4bfc4352e93c875a7954312147a702451c88a93c8010a8fc62484a53a4e0908869f0e4244cd4008045fa9c2a35ae96bd]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 34 642 [0x3bf7960daeb972e396afdc1a2d84e6a2da8355a984665836b1abf705b2f5c1b9cb]) (by decide+kernel)
def stopd5_4:=stops 32 [0x1531d7511ba605326a018f547cb24824516dc4da5f6c2f924a17db0be44a542fb617caa59a482451e97da17caa4bad8244d32509c805430fcc55149e4008347e623e69e593101a65900c53b0eb547c7284642426de87a219abe9492a56a4da122bd]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 55 648 [0x35f71c1975f632e1d93726a3659fed75d5acd26a34f76a8d4da55e673b99be9ce9dee7eeae58355abacb57661e98e0cb97aecf2cbd7]) (by decide+kernel)
def stopd5_5:=stops 32 [0x820641c8a368eaa8a328ea69ea8ba3a2af54ae4245220f45340032a3f15091188d6229fa6d5c4ba41a003951f8abc54da84891e85cac0040539f98e43755704eb594f5368489442d30b151f268489443d00c7432c54d30a838cf9d]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 100 659 [0x21baf2d5a1f47d9695d7972dd6575e587eb0d97afacacbd7868ad72229132f5c9b2dc6fb7586bad72b5caed20dd68ba6d16a1eebcc874aae732c1a98b75d45bae5e68d56f34c773ce5ebe94e8597af5f754e5d476501a2dd7975d6ed337]) (by decide+kernel)
def stopd5_6:=stops 32 [0x383388058d038dc0009c6449c764c1c6c914da403152c5c58e502a4b2c921556d2eba974f32680103ea7e2aeb6090136a8e8f5d651740062b33f0a8a60637d63aeae9746c4f34d51d45d00362d2a20df411f1a8d6e047b016d15747a01e33508b47a0372a3e3509114bd]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 17 677 [0xd797ac1b5969fb06eb49dd62dd6ad975]) (by decide+kernel)
def stopd5_7:=stops 32 [0x4a508b904d9a091ad84012507ea104d8d1f1a7033b04da9cc04e938f1ac400bcb01167181554b901b8e1f8c45e549055525914e800604313c23115355a453031cd47c040bcb0717302055596512b97a115698906c20e0e3f488057222a919c4e646591154c08ff1]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 20 626 [0x35dbf0aa60a9e09de0aa20aa60aa2a854f46d31b4cb0a0ea85530551054f56349]) (by decide+kernel)
def stopd5_8:=stops 32 [0x1c6e0004d3261d9127348f3298e561a74926f2ca3900e666408fc64dfc5e4f3a4807192869d25554d6453839d27320047e32aa69e4033333964c4017ed6554510949e428c83a4874ab4f834ec328ce5012047e4900c54f12363910b0468fe9]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 21 682 [0x6f5f60d26ab569b45a8dd766d73cf3960d56af3]) (by decide+kernel)
def stopd5_9:=stops 32 [0x1c79d2572964f3c70f2120e800e347e91112986279a00e0d1f8a444a49c9e5a4800430fd222351a3e2cbd720040f99f8c721a65994994e78338a63ce93c19640394887490cb7294969a92001354d67a4e049e6b2d48659a187e31945147201c6432c04693c9]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 43 692 [0x6a74d36a355bacef6aad35dd74de7d73cf363dd7c9a0d16e62d06937316e698345bcf76d59b5068b6bad3]) (by decide+kernel)
def stopd5_10:=stops 32 [0x1ea8b9002881fc2422c130136672112d00dc68fa626eec37361bab0dc58298418198381310445281243e392b513c8a740031a3f88ca60284d398ca0430f8e509d3c8a6066b2019ca46590031cc42cf531c9e7a490c9e411e34413c9]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 68 635 [0x16b4168416ac167dac2ce82cd82ccb585976bfffa161c16a41655ffaac2d3b9c2c2b9e167c164c1694168cac2d082cf82bf82c882ce95857d059b05996b0b1e0af657c7a91cebe164dac2c482c8b58597059505930591058f051b1af857373c2c582b995858d4615bc1634162c15bd5f7]) (by decide+kernel)
def stopd5_11:=stops 32 [0x664031e093865e05faeaeca1d8c3e8010cd56218575b27528b5500c785f9f597611f410d9abaebe3e820e545d004b51f0d43e5815a09aa8919750f96056b4d00d99a8568245d0f555761cbc04d03d483880e04782147e4909bc0c720a03692714790996803c04693b1]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 12 721 [0x27f85af05af05ab23ea3ea750b56aeb]) (by decide+kernel)
def stopd5_12:=stops 32 [0x102c546bc1301c6c16762260012761d08104cd43d5026d174002187d2a63520520657438d059d3d58974c3b21ce5e42bc49d2b200c163f0ae66ccd47e52eb26cc550080a1f8a892a5d1f76590031ee322c2d66732a8010e2ad8d573200451395]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 16 687 [0x16e16cc3b00b6602d880b620b5e0b5eacb]) (by decide+kernel)
def stopd5_13:=stops 32 [0x7883a4ae65970d3120d80081c14e9e113cc70cd239d240081613e98a15b10a59819d8131d09b419b1bb91130298182858c893a0030c3f0a85cb029f8338880a16382263517f6065e461d3cce569a6e425d0cb0c086270a84d92cd4dd]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 10 730 [0xd16d3f2545b506d3b35]) (by decide+kernel)
def stopd5_14:=stops 32 [0x8de5aca90a209a5d1b560c9ad9048971f07490d26a79e38782881ba001f640fe2211609210136a6af4b9a1041c55724e8018e2b08f34d5c8ba00442049c2a78ae80d4c5458cae8011a8f86ab98b241b0010382e53c22798e19a40081f7049c6214e486f9]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 42 733 [0x1b6da9a355b54e3ebaa0ebcec7eebeebcf336a365a6e88363eb960d51d16d451d0658b73e7836baffb]) (by decide+kernel)
def stopd5_15:=stops 32 [0x82629177033b29d0cb345303226052800663bc86eea42d59a296d009ea41ba2c629a6a0da2e45d14d000c30fa5757047514d3400b18c3e1a8a6060d35053036a53a1662c687b08c19a680d4ad620b1a6d24338347904b8decfd9]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 22 740 [0x17540cd0ba60b9a0ba20ba602e782e882e682e899a7f85cf142e78d9ffef5]) (by decide+kernel)
def stopd5_16:=stops 32 [0x1dad1da5026c822c66d0f6024e800c1127d15103607d82c87cb2606856e56a8f4c0503d57217420410c3e950ca4685d00b9a0458270136b000c3367d1508b63514e060a1187e155ca7434f831a859ae61de44cd84d8006880862f02ae45d14d000c30fa54767827576714dd]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 15 747 [0x1bb3af584d068b4dbaeb1f5a341b5]) (by decide+kernel)
def stopd5_17:=stops 32 [0x6830fcc4e149e400873164c40e9a1f2c87ac045d7811ecaa206c0fb80ad211e0a71f2af637f43d081f0ad41217a751b7408127bd826c51f2d76d0fa0a025d872ad09b419b4da0b031d09b808ba0a70449f2a8627145d7808224f95451ba4e236a9e455c26d0f4122807cb547c0f403c0441395]
set_option maxHeartbeats 0 in
theorem stopl5_17:stopL5 stopd5_17:=stopg5 (stoph 14 725 [0xbc60bc2cdd0bbe0bbacfdd1dd3d0bb60bb6d75975]) (by decide+kernel)
def stopd5_18:=stops 32 [0x75912ea60b147bc13aa63cb35d704ba994950f432dd0c3e350b12887a016281c6c00a75d0cead930ede9742c49eac2cc9a01999930e9e69a018e8e69b99030eb26200f1747cb2c910218a5d248a02c51ebfab64dab143a3e4d0b16880dd74b9]
set_option maxHeartbeats 0 in
theorem stopl5_18:stopL5 stopd5_18:=stopg5 (stoph 25 625 [0x1cf0bda0bda0bd60bd20bd60bd20bce0bca3ddbf0bce0bcaf756178c177cac1bee178417755f7]) (by decide+kernel)
def stopd5_19:=stops 32 [0x89500dce8f8d4521040c83914a5149d1dcc82c5220f45340033a3f150b14050ba66a16287a22ee9ac402198c3e1a982ba6d2ee25b483071e69ab8974f38e1c948340073a3e951016286a79401c3a3e2d1016287a799340087431395]
set_option maxHeartbeats 0 in
theorem stopl5_19:stopL5 stopd5_19:=stopg5 (stoph 72 759 [0x9a6d56e6afdf1a8df757af5b99b75ff7aa1326df7561eecfd7c1bad9a2dcc974ccfb935fa68345bcf16d34f7b027321241a9bb45a4d36d4dbaddbcfcf3b6ebeadc84d068b73168373]) (by decide+kernel)
def stopd5_20:=stops 32 [0x2017342e85084700021c27c62705472aeb4d5c574225554004207d2a3fa1ae8eb0153400428449f8ae44ba3f6112caaab64f6cd5de45d4c1dc0a108d000428439f854c1c20c3e350871fb4751060ec6aab23821f26880909a2e9060e3cd35ddc823baa174006f84f8c4e157ed80974265401e33508b74bd]
set_option maxHeartbeats 0 in
theorem stopl5_20:stopL5 stopd5_20:=stopg5 (stoph 7 777 [0xd7acffd79eb]) (by decide+kernel)
def stopd5_21:=stops 32 [0x382861fa14010ab1a860b044cf3071732688aa9a860a65400838393c0a612299349154d453401694707fa43f22802b9087c6a1ae5d59070b2a8e59a33ea004fa10f96bbe8faf1753c8e1368010cd562181694080895abaef61f403e0873e350994ea006335642e6dd]
set_option maxHeartbeats 0 in
theorem stopl5_21:stopL5 stopd5_21:=stopg5 (stoph 10 626 [0x13bcee185c185d9861755dddcff]) (by decide+kernel)
def stopd5_22:=stops 32 [0x3c38faf0a2d69ebc187d18c1048ec6ae1b298181655f8a4016e10f89a0063353c8e1368010cd562184648804b55d7810fa2983837542d00d051fc1437420c3e6aefe1f57293400e687e85101bac6a3885d89a002ac61f854c2c72410d5451f26880a2e80082830538d]
set_option maxHeartbeats 0 in
theorem stopl5_22:stopL5 stopd5_22:=stopg5 (stoph 15 750 [0x187418641875ac30d830e82f0830d930c360c32d61865577]) (by decide+kernel)
def stopd5_23:=stops 32 [0xf2cd4051aa9e4da29480706b9f269c3904080d840d99040e540e38745d2bd50a510db2d2bb1cc4d3caa5002141fa147186b2687cb02b5aa87cb02b5a6806ccd42b55d2195b49fc227af163e8e386baeaf121e9e470b6984402d6dd]
set_option maxHeartbeats 0 in
theorem stopl5_23:stopL5 stopd5_23:=stopg5 (stoph 5 783 [0xeeee0daeb]) (by decide+kernel)
def stopd5_24:=stops 32 [0x7932bae1a6b66aa1d2c99343dd96513479634020287e2a24a110f2297420ccb4d78f1ba81e35ac9408ed0939aa88092ea27000e70d70c9a00438ab66550cd68f346e628e2a79534335ccc8071f83591e6100e087c9a1d25b73335641ae50fd5]
set_option maxHeartbeats 0 in
theorem stopl5_24:stopL5 stopd5_24:=stopg5 (stoph 4 784 [0x3b8b41b5]) (by decide+kernel)
def stopd5_25:=stops 32 [0xf3395a526865860831382a0021ca1f1abcc92c08745d08162a35e118ebcba3ca95d0e360b3b113001863a33a871238a8ba102119a880a2e800830fa54c043a5d789d451069b38f50d70ed7010b1f49442801466ab035d0ba002163e95301ae8bb99b3351f908dd]
set_option maxHeartbeats 0 in
theorem stopl5_25:stopL5 stopd5_25:=stopg5 (stoph 26 785 [0x1ed34c9a0d1c39016d75d759ac1b5069341b5069341b5]) (by decide+kernel)
def stopd5_26:=stops 32 [0x20e0e3cd1a014eae64d7e1400c6953ca9a2212c54f3401c04189c4a791c26d002021cf8d4f2384da0041c59f0d50ad8852cc0cecac889414c0c114e850aafa1e80c8c3a798e383328929e64d10142c7044a6a2fec0cb0990f9d]
set_option maxHeartbeats 0 in
theorem stopl5_26:stopL5 stopd5_26:=stopg5 (stoph 19 790 [0x23bb834ff4f62ef5f6efaf5c7aebfef5fb]) (by decide+kernel)
def stopd5_27:=stops 32 [0x45c21cf8d4c3d36ab08469af3ab6a0ba023cdb694171f27941ca41937c1e4e508c3ce68e2bf407ea20aa5d701171f268e41545d5c99a41c1c79a3512e607501e72102b2e85709a53ce8038207f0508b49a9e7421c0e3f82bb2e380080841395]
set_option maxHeartbeats 0 in
theorem stopl5_27:stopL5 stopd5_27:=stopg5 (stoph 36 792 [0x1ffed7f069b834dea2d26a7526ebd6ef4d77a6bbd37dbbd34da4dd6fb759be94326d77cc5b5]) (by decide+kernel)
def stopd5_28:=stops 32 [0xc102253854785721742043043f0af653a203398aa017380ce5422d4d453818238aaafa8285e7c61f0d5729d0d3e0c6a166b987790b3613a0d1021fc15594cd45340030c3e950fde08ea28834d9cbaab1af2b91745340030c3f15e08ea0087461f854334d010821cfb5]
set_option maxHeartbeats 0 in
theorem stopl5_28:stopL5 stopd5_28:=stopg5 (stoph 40 787 [0x6bd6190406416b3dbb8635063d6bd7ef5d7b3114ebd6ee18ec18fdec31a9dc31e933dbb863d6b06863b3b9feee18ec18ed5]) (by decide+kernel)
def stopd5_29:=stops 32 [0x30476897002070b6a7077a117c30d9ead217c30c74e3e475672371039a1c0180c33e0bbc3047849c7cab813b17a61f391d46dd8103e15a8442f4783874ea1029e87baf249684922028ebd956c0c0c3b398f022535420a55a2ae20287a8a0303855d85af082ca800900f9d]
set_option maxHeartbeats 0 in
theorem stopl5_29:stopL5 stopd5_29:=stopg5 (stoph 3 800 [0x77f75]) (by decide+kernel)
def stopd5_30:=stops 32 [0xc0d7b171f99895d0dc8f14f1049a900302227c2e3924f0795577a91fbd38be152f4a86dd8d000a91431381f6205494f7cb941e561608cb8010382a5381d0d7023d80b6845a1e8a68006187e2ab917482c0040e3f15c86e846f04ea61e8d1740081e33e357871ab7]
set_option maxHeartbeats 0 in
theorem stopl5_30:stopL5 stopd5_30:=stopg5 (stoph 10 801 [0x58e0dd62d2d63d6b79]) (by decide+kernel)
def stopd5_31:=stops 32 [0x1ef40fde30207d071a75001e7187c2ef76791ad714bb03cb0e0062971ffb48125427801430fd0671732588aa2cc008383982f0368bcd1d8c50010ccd922056dee53b7b747b50ef5cdecc5f1397b15b5ebc2fbc20b1c2f5eb54f7ab17cc4d0c46722b8098b8f97]
set_option maxHeartbeats 0 in
theorem stopl5_31:stopL5 stopd5_31:=stopg5 (stoph 20 803 [0x375959215d20d069632594d4b29068b42909d7d7a4273]) (by decide+kernel)
def stopd5_32:=stops 32 [0x3827500cccc9874f34d00c74734dcc82f1f075e060a829400310a9f0bc27c14da290ed13c40bcb0717240040aa9f0b845a6f9038515c914531756b16e00ae471f00813070f85d0e438d0fc05b422d0f45340030c3f155c8ba416002071f8ae437424f827530f7edd]
set_option maxHeartbeats 0 in
theorem stopl5_32:stopL5 stopd5_32:=stopg5 (stoph 13 806 [0x7fbd16eb069befeeffebbfbb78f5]) (by decide+kernel)
def stopd5_33:=stops 32 [0x58860a52137b24209487c494d24f404de87e5179a1d86e9a62534187c0374d24225343e1980131787c2eb92b98a99005aa97cc9bb238f45700802d4f85e026d00132cd422d1e844a9a8a680067150a118c6a41838f34d5c8ba416002071f4adec8dd]
set_option maxHeartbeats 0 in
theorem stopl5_33:stopL5 stopd5_33:=stopg5 (stoph 19 807 [0xe7d3a77af7b77bf7c77cf6939d7369b79e8d46ebe58f5]) (by decide+kernel)
def stopd5_34:=stops 32 [0x40f884f00f0d104e072ad4bc2651e237144187844a6e26e6eec37560a60652f2845d99be18c43700b8d1f037361b8b173cc70c9c82840e62e78a538417803c68fc0e2250c3e173c93c0081cd3e1794887b69128ab21ea2f1cb3ccf]
set_option maxHeartbeats 0 in
theorem stopl5_34:stopL5 stopd5_34:=stopg5 (stoph 44 693 [0x5ab065b065905a905a5065b05a3059f065b059b05991a32165c195c19641654164c194c50b22e785890653064f6b0b0e0cae0caa0b0a0ca20b060b020afe0ca60afa0ca20af20aee0aea0ca2032882b9b3]) (by decide+kernel)
def stopd5_35:=stops 32 [0x87fe24802dcb0cf937e39d5bc7710f5caebe687a402f96b9be48ee615b515c02013f3e2ef8e3bbc4dc4dc530306e8c3e001a2e3e0418394b880a7666b10c06ea3ef8a2f89aae4af016d08b43d14d000c30fc55722e90580081c7e2b90dd095e0f5]
set_option maxHeartbeats 0 in
theorem stopl5_35:stopL5 stopd5_35:=stopg5 (stoph 15 814 [0x1afdcbd743d06a2e8345baea8ba58f5]) (by decide+kernel)
def stopd5_36:=stops 32 [0xd9415a4925c03666a1f2815b191743e5815a296a07c99b1846c2b491f008131a0f85ce4473d377dd1f49fdf6d1e9c8963a6efb21dce4425d9393f9445e80a0d2b922bc9fc93d1eab9a2b88b70048a14a7c5df5c7764442abbea9ddf4c7d0b77d14da292b92bac2c543e16ef9eed]
set_option maxHeartbeats 0 in
theorem stopl5_36:stopL5 stopd5_36:=stopg5 (stoph 12 816 [0x6fb06d47d9acb6fcf7e5]) (by decide+kernel)
def stopd5_37:=stops 32 [0x1fb46e8e3cd343952e9e5201d18f93493f5a3d7843686efd2c7e762eaf2c5775a615afcad555e515ddb2730ad0f943f1a3f0a2baa3efaae1ee81b29cc3e5815b19aa8d0aeaaea93c3e5815b19a68d0a6d4460f96ca0020ad6c88f97]
set_option maxHeartbeats 0 in
theorem stopl5_37:stopL5 stopd5_37:=stopg5 (stoph 9 727 [0x3dd58c710790c3ef75]) (by decide+kernel)
def stopd5_38:=stops 32 [0x59287268fce55c3dc39516cb254d8e3cd2c3946d86cce4d31c79668a2872a5d7844695c6cc91107289f015211f170e50be203a5200b983035e48f85e02da11687a29a001861f8aae45d20b001038fc5721bb1b8275b8af68bb18f103e4d7efb088c366dd]
set_option maxHeartbeats 0 in
theorem stopl5_38:stopL5 stopd5_38:=stopg5 (stoph 6 817 [0x2eb06fb8f5]) (by decide+kernel)
def stopd5_39:=stops 32 [0x3e5815a19ac07cb02b58b1598c3171f96c8ae19ac9e1f05d0068a8e892a80056943e0bbf88ccb26bc62fd18eee30040e0f85c495b22ba00d151d1255660ad287c2e62eababea5d7865f320e87c1d0f96056b66193c11d3e55e81ca9743a5e257ec36687c3a67257c4366dd]
set_option maxHeartbeats 0 in
theorem stopl5_39:stopL5 stopd5_39:=stopg5 (stoph 2 784 [53]) (by decide+kernel)
def stopd5_40:=stops 32 [0x20442d0dc0145c7c2eff24b055d07d4ad8bbe4c70d8b8e0b1320f52a102a5c6bdfdd874006cb098cea9708116f62afea964bd58b8e1b070599907ab508114c4461e5001d150204c3171af258487e87c2042bd8bbf98dd301c6c2c50030d8f97]
set_option maxHeartbeats 0 in
theorem stopl5_40:stopL5 stopd5_40:=stopg5 (stoph 66 818 [0xf62db7a83ee38277e29e4f7e9e48fb26d463c78e7bf01adbf7e57d829fcd44639efbf07d8c73df7e7b06951f621ec11]) (by decide+kernel)
def stopd5_41:=stops 32 [0xe1dd69510afec6ab880d2002110cf85c665076d7213c665c1db1cd0e21105200452a5d712e881c4e67e150a75c8970020718ca703ae24f002058472703c00a0f4e44ba72e4f45303113a9d0a12f747affe8ffa81a283bbc13a892868a2e880a12273e1a868da3c7d35fec7b2254395c8dd]
set_option maxHeartbeats 0 in
theorem stopl5_41:stopL5 stopd5_41:=stopg5 (stoph 24 824 [0x19941a2d068b4a42b39eb8f506dde836f76b7ba0da97b4eb]) (by decide+kernel)
def stopd5_42:=stops 32 [0xe0f2a1c0128903f0a845965a8d47068b8a872a8b87bb81b2b262070a29f45560d86f6c58161bcb1718362a19eca8c70a2e21ca8018353ab8374344634a805cc2f08344f1f268c1ae42e8870e7985c43868700b945cf1a688841fa7c9500172a5d712e80103ba41395]
set_option maxHeartbeats 0 in
theorem stopl5_42:stopL5 stopd5_42:=stopg5 (stoph 51 830 [0x1ae9a576c365baf3f72f6baeb6daebae2ed477b6d758eea7b5c1dd643739ebaa7e83406a8ed75eb1d693a6e93b87a0dd75]) (by decide+kernel)
def stopd5_43:=stops 32 [0x5f5822eb912e0051299f83a9aa1b802751431381d722e8a68006187d2a3bfc11d400a6ae3e2b0063d868872a14cd5d27553d11d57531452f452d5743dd03655b14544455c8ba3b11e3e4d9cabe24ba3068971f03a2100689f8a98da37701b2a19868907828729e4c380101a241395]
set_option maxHeartbeats 0 in
theorem stopl5_43:stopL5 stopd5_43:=stopg5 (stoph 29 832 [0x35d9e868f6b0d2a0d2e0d2e0d1e0d2a0d2a1575decf758693068f14346b377ae7acbaf58fb]) (by decide+kernel)
def stopd5_44:=stops 32 [0x409078c3e950d0168bbd11287400c1ae3f008b2cb680030f49f85422cb2d80a180960e5d4d45381889da54284bdc61f0d460d41a7d180b31835c7c3a4338107c042787c2e1fa43288072dbca134d1f922e8684e8500603f4627158051eca044651b622e44b800c30fc5782eab857450e5446462e140068909387]
set_option maxHeartbeats 0 in
theorem stopl5_44:stopL5 stopd5_44:=stopg5 (stoph 24 844 [0x2b9858fd60dd79eb2eb2bbbbafeeb73dd60dd60df75]) (by decide+kernel)
def stopd5_45:=stops 32 [0x604ec1ca87c3de022d8ec0a6c366025b449c087c92d09246bc0c0a771072a0c7d5d1578087e0649b807824a7c2e38683829d907a40ba40aa409a3d8112cb65b01e83d25e845a1f018a01f0e928e44ba56e8f98e8d9a2034520db57217470d60810c38231393]
set_option maxHeartbeats 0 in
theorem stopl5_45:stopL5 stopd5_45:=stopg5 (stoph 7 849 [0x8fd750]) (by decide+kernel)
def stopd5_46:=stops 23 [0x4108d77811ed54497a25d251809b42054dd07c704cd97a99d0c41e3867c728328f43178a968e1b0704d9840f820f3e3581f5b56156781d41e95b5615206d571b740818083e36ec0811d38f97]
set_option maxHeartbeats 0 in
theorem stopl5_46:stopL5 stopd5_46:=stopg5 (stoph 16 850 [0x6d4d66d0682dd68daeb16a3731]) (by decide+kernel)
def stop_d_5:=(((((stopd5_0++stopd5_1)++(stopd5_2++(stopd5_3++stopd5_4)))++((stopd5_5++(stopd5_6++stopd5_7))++(stopd5_8++(stopd5_9++stopd5_10))))++(((stopd5_11++(stopd5_12++stopd5_13))++(stopd5_14++(stopd5_15++stopd5_16)))++((stopd5_17++(stopd5_18++stopd5_19))++(stopd5_20++(stopd5_21++stopd5_22)))))++((((stopd5_23++(stopd5_24++stopd5_25))++(stopd5_26++(stopd5_27++stopd5_28)))++((stopd5_29++(stopd5_30++stopd5_31))++(stopd5_32++(stopd5_33++stopd5_34))))++(((stopd5_35++(stopd5_36++stopd5_37))++(stopd5_38++(stopd5_39++stopd5_40)))++((stopd5_41++(stopd5_42++stopd5_43))++(stopd5_44++(stopd5_45++stopd5_46))))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 (LA stopl5_3 stopl5_4))) (LA (LA stopl5_5 (LA stopl5_6 stopl5_7)) (LA stopl5_8 (LA stopl5_9 stopl5_10)))) (LA (LA (LA stopl5_11 (LA stopl5_12 stopl5_13)) (LA stopl5_14 (LA stopl5_15 stopl5_16))) (LA (LA stopl5_17 (LA stopl5_18 stopl5_19)) (LA stopl5_20 (LA stopl5_21 stopl5_22))))) (LA (LA (LA (LA stopl5_23 (LA stopl5_24 stopl5_25)) (LA stopl5_26 (LA stopl5_27 stopl5_28))) (LA (LA stopl5_29 (LA stopl5_30 stopl5_31)) (LA stopl5_32 (LA stopl5_33 stopl5_34)))) (LA (LA (LA stopl5_35 (LA stopl5_36 stopl5_37)) (LA stopl5_38 (LA stopl5_39 stopl5_40))) (LA (LA stopl5_41 (LA stopl5_42 stopl5_43)) (LA stopl5_44 (LA stopl5_45 stopl5_46))))))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 615 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0xb0ebec16a6d0c642d760ad7d44b47dd2ff4fa29839b6c14915b3d82748250480bf22b4411a7d24114db506d3e8f8b08ad4009058f47c58642638088acf8f229818575ae8f8a120864a05747d503e286428456be920aa4da2ba21afd]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 77 618 [0x5fc11b632c0f2c8c97014cb043c601e59192c35c59d592edebb386d965b88d1bf15cb0dabf7366da9999c631834de34f5c3f1c962d8f3]) (by decide+kernel)
def stopd6_1:=stops 32 [0x5303226b5d84348412fa41839ae9c04be4c8d523e8658f6bb07ebec1ea3eea0e824fab1aa936c1da3eeac5a41c97d38097cbf69ccaa42c4a41ba41aa29ca419a418a7d14c0c3e2d760bc12350f8a7d04b0eed]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 76 622 [0x2a13a40b4196bf88a632c2748d84e74b09ca80641965b8a67bc0e138c460ab971c97184b886425e7cda65b960cb97ae541572c96138456582bf8cb]) (by decide+kernel)
def stopd6_2:=stops 32 [0xfbaefd6459ae86dafafbaefd40596ec822d4684a4b22c25c4fa29b68050cf43153f27d7f48a6066f239b48067291831821899859848e483e07587920d74e1cdb7984504839b54fd]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 158 626 [0x687e648f5e14a51850505277bdbc2928281b5e0bb0a420a3e0a2217898c0a460a42028d82878280bdc96ac28f827f828e828d827e95fbc614656c28bbdc28a8289a30a220a1e09f60a1a57ee13e413dcafdc28582848283827aa581414140c0501013fc13f413ec13e413dc13d51ab09e609e20277ad84ed7b84eb5455cb23f9,0x3eb2152c142c4b8925f590a92cf852d2b1cf85470545053f3bb2150c150414244bcf9429fbdedbbb214f4eac852b2b1756429d829c829b8a14d42518f5c283829982988da91b7ae14bc14b414ac463f33afee0dbc291828e828]) (by decide+kernel)
def stopd6_3:=stops 32 [0x1c91aef24fa29819aebed4033d48dd42cc633d89211a197189f5fb4f2fae1369060e6ba00431a8a6066ba019e886ea196999ed64fa9863757dd58bebee982fa29839b6806669058fbd]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 133 663 [0xb882a98ff02b6adb2c2bb82ba82b98ff0ae231a2f2c76c2b78ff0ada00ac60a8a0ad65fc0ad20aca0ac65ff9b9ff7b6159c31c8f20565055f67c2b182b082aebda1fe157c1574043a055b6be11e81564155c15547f8154cae1698a665c2d20c725487bc42a882a7a3dfc15854d014e4053f05373b0a960a860a6a56152414f55,0x435fa9186a42c182bea5a160415dc158415ec15fc0575057d057b0534497cf85a42bc842b98ff0ade241902]) (by decide+kernel)
def stopd6_4:=stops 32 [0x2ca28ecf5085164d020845ba906a3ee935a7d10d60a39c67900cf5228bf58b22aba0040dd9f9ac2382404cc84686b47e8a20db423d3ee057a18536df1211a1d71fa18736d0894fa29841819400725ec84840fdd]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 100 683 [0x53e5db8878cd64bf212e109130979f376f5f2e585972b36165dac2cbb5a7b3afd42c69582058b0581544c742caa3f1ebcbf6323290b225639f0b26562b00b0e0afe16867b1d3c2c995f1816441614ac83a40b1e0afa35d0b1a02c582af95fb8162415ec161c15741614537d57ef5]) (by decide+kernel)
def stopd6_5:=stops 32 [0x4f221a9f448513d1eaa1a2c4a7d14c0cde5130033948c10de4a31fd249bc890b05959c886b051ce2a3e790914f508d1f4008547e6a6de091f45303064b5d1f55b4a1507ad7d1b14da298182ed51f17400267a136428e192fd]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 110 716 [0x47e5c701a4b15bbaebdff59c956fba982084b76084d2acdccb572f38f25c6475971cae80d1584b764b575d79b83639ae41e07e5cd332f5f2a596adc82bf8cb8edeafa7c6af8fa612e30fc7d3d7abc23971ebd5f1c7cde587]) (by decide+kernel)
def stopd6_6:=stops 32 [0x434e7d1f513000a3b3d84d2fa51849b69a6f2242c16554af451c4353e890a7a28e73a9f5085164d021ba945ca42269bcbee906afafba4d6a93e890908a3d10d4514fafba896bebee97fa425a424a7d10dd4a1e52795468ff9]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 125 723 [0xb7937dcbafbf71fbf758fc74f2026d808c7c16cb15bba9b855d84b230a272db2926ab425c630922d46ebe60351a12ec84bac68dcccf84b976cac71cd7cc564e332e3e0dd5d4c8c289cb4c8c1a14f9d971d4dd3976cdda9996534c72315af735]) (by decide+kernel)
def stopd6_7:=stops 32 [0x18c10c4cc2cc246981d69e4530331230433d28c7d6921216136a052859433213d0918219e9463eb492bd16534c72898019e946125da21a69bca07aa4fad848582ca21aa8fbd]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 148 717 [0x5c705bf05b905a7476e3b7abe6a98fc74f974dcc6177c2b0bb60bba9616bd324c79ef08ea2900bb2f7cb2396175daecf0bb60bb20bae8f02e18126a90baa15cbd6174c1f561745ae3825ff2ddeb68e65abd60515c71e0cb2cb0b9e2da5daeb31c0b9a8d5dbe585c505cb6b0b92b785c705c54bb69c60340b860976f8edf58feb,0xbde9fd56bacc617b417ac17a56e8755aeb347a2eb2179c1794cfa5dd7974fa178c1784ac2e69d8]) (by decide+kernel)
def stopd6_8:=stops 32 [0x7dd30bebeeb25f5f75017db0cb8db513002a55a489e121296da1469612a25c2fa29841819839b6a260057aa8a2e5244252818a9f8be8a6066f2015caa4868ff9]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 130 639 [0x13fc61f00c1e8fc66e179c3cd212c30682f28cf84b976c304a3c1971e060b00cb0c1210c0e0c0a96180c180417252c8c2ff82febde275c859d26160c6f2c3eae5db0ace3796985394b3dcb1f7cb1f72c29b8b2f5c6585fb053504646059d4b239617e417dc2173daf5a7d5299b7d40bde0bd60bea0be600be24a249750bc6575,0x30a83079d8613539bf8611]) (by decide+kernel)
def stopd6_9:=stops 32 [0x88a921442a281e4fa41839aea267afb500cf523750b95080a76f26de9f4530335d1099bada47edac9f5130032d7e6ac6dafcd30db439d815eda4530336d00519ebeeac54fd]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 150 779 [0x4befd08c25a4ecbb652fcbb60b4de5d45a9cbd7c7be41cc36a351764775fcdeb9962c54c6e8596aea9dbadb37acb976d2745339138f476b1e5ea6f3cd410971d425cbe5d8e1456ee3cac7832c01a52c198c1a7bc01a537f8c5dd437c0a4b8e3c971b34aefd934a351069b55cb16bbad395f489c758d3]) (by decide+kernel)
def stopd6_10:=stops 32 [0x3ae3f45106da18e9f7033b2bd0c2976aa9c80c435a9f430e6dbb93e8a60644c85340a6106065001ca8f8d048a3d20c1cd7513002467bc9108d3e8a6066ba019aa418dd6124454ed]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 159 795 [0xc3f1f8fd8f5e4e4bbaa66d14f5abe3feeaae3c96addfb4dbae5d74f49f4dbad5cb0fd79a6dcddd64fa555cb36ebcf376d37da47a5fa67a87aa7a01e2ce957a051cf3afe43f1c71d0acbaebd353f6aebaffa07c75267765add29eb539751f490fab9629cb5fdf60d4eff63468b6f74de3cc4bd2a50ff0a26523e332e9a11cbacb,0x4698b47d8375ab0fc7cde3e9db2fb0fbb2b1f8]) (by decide+kernel)
def stopd6_11:=stops 32 [0x7ad83629da182ec51fa69bea07ad8362a7a29a00182ecfc3a29818e85aec2ca7d1b148c72505d9e606c5975f9500176d6a20e85bac2ba7d58a0bb30d761553ebfa47adbc8d8b348a70305d9c049cb23625f43064add0bb1f543c41d754fd]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 89 658 [0x25866f066d066308792e519963ac0cca04572c0cde033680335a249065cb7d65f590cd25fc0cd20cce0cca9620199461e4bd7c0cc6d6036e5b832cd7cbd7cb8e4b0f187b76e5c62bdddb8c32da9e5db4c0ba68e9f5]) (by decide+kernel)
def stopd6_12:=stops 32 [0x1c987997400871530192d7617d21751f453818e0649f964033d48c103eaabaa8ec00cf4e025f250a1368fa29819ae8066a48acdbac2da7d00b2a08f8d43d47e8f5b06c46f41192b4e85d87a8a3e2e8f5904b6e070c95c747adc1b104b9a182ec26cfdd]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 86 824 [0x17f116e7e39af807824d96155bb132cd7db26cb57ee4bae72f3e2d57959673ab976eaaf3599335068654ebac792f9e3384b06590792f5f2592c7582b9601c960af]) (by decide+kernel)
def stopd6_13:=stops 32 [0x67591099dc6b33c8a7690051ce5fb2b1bcbf64c1c60b89797ecb26f2fd94009817e80a365865465c67914e0e76944e002408fce5d091a891d1a818acfc7184c61f20b038e84daae800c0832539d]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 82 824 [0xd2e0d2abee4349aca92dcb0d120d0e972c34883468342ae59b70d228c34783448ba66dc346834583c7cf6e1a252ed868706855b868307baa659672068167e596926d5fd7376edcb37cf4a484bb7af9619fc1c572c572d9f2eddb972cd870395]) (by decide+kernel)
def stopd6_14:=stops 32 [0x63838fda45549b99e45381913814e107033400738e483839d6513801239cf267914e0675900e629063b8c263fa620251cd48782045583ccf241c1ceb289ce5fb100d722122bc4e2604293d9]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 128 646 [0x5d8290835c834b835b828f8dc9b3ceae5db0d6a0a3a0e1abc1aa41acc1c35680d6a0d66e792c28d99c9364d8693007371cb0d622dcb0a320d5e0d5a179b8ed86a506a349b21a6c1a641a552c2d0aa6c350834c97fa96e5869f1b0d560d520d4e0d3aa9b0d4a92a410d460d42034f834eb5f25c9527e4859f5434d8d86995ba87,0x16e1b141edc35e835b8353833f8386bb5be5cb19d586b5052301b0cae5869f06c17386bf06b34b561af41a746c3]) (by decide+kernel)
def stopd6_15:=stops 32 [0x7417e5980a365865465c67920e0676900b72481163f69784848d4f229da4039cbfc24943b4862b3f1a51e0260c04531b07a8fc9c1440fda45e4818ecf381cecd72185374829cc7413660c7066cff9]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 91 867 [0x5437afaf5ced9353b7537e75fea4bdb37c0e53afbab0ee0335f70d26abcc3e64b679b6d87aa6e9b75ea9bb52a07b3a6df30f88cfbe6dd7cb097afd7936dd1b0df68706fbabe7b78b55dbf9edca7cbb79dbf7b7cb]) (by decide+kernel)
def stopd6_16:=stops 32 [0x14e0675900e72ff8887590cb6b94c91d65f135a71fd2f7cd66e94c31ce219da40147397ecac6f2fd930cf229c1ced201ce4a3b4e62ce72fd97be59167590db6f2fd97be50166d90445a68ff9]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 140 888 [0x7d5ce9ae62d564d76c34db6edea4da8706c99376f9e473544e6190cd7209a966a1ea5b45d26fb16a36a1b16dbd59a01c4f3d9a874eb6f980727fdff9d5d6d9bd357fb695edb9b5daaf9b9b34f749b4dd7d6d70f9a91d21b0cce70e9ae7f329b6955f3e7f346e3139fb48a9a86c33ebfe65fdbc4e6b954db73e8d57cf954e1535,0x1d3a874d1b0de]) (by decide+kernel)
def stopd6_17:=stops 32 [0x53841c0cd001c68fc9447241c1ceb201239cf267914e067597ec4039cbfe291d642cc639cc404c75a862bcbe087d279bcbd3876920e0e7597ec4039ca45f1106861facbc103e608ff9]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 179 923 [0xddb26f753d7ebcfa34d6da60d4c3b348745a6e1ddb985fc95696436147749aebe5bbcf6696ed4dca4da6fa8d3bd0e7b36b6cde7cfcc8f630d8bebcfafb6dd375a57a6d5bdaaff8d4687169357fcf8d4be6edcb40fad4afe8daa34df3f5bb99b6975325bcfcf30ae92aec4bb4d964d7afe64da9b55db4f32dd65f5fa94f32fb75,0x6d27dcd5d65baea8bb2dd7a7bcf5f6d55c375a1ee6edc7dd79e79e7cf5948b55aed31d37d45d5fd6dd9bda5da9852ae4f5341dbf]) (by decide+kernel)
def stopd6_18:=stops 32 [0x4941f9ab62fa8940852c314f9ec3087d44c00c14b57e57a236ce43159f88159e452d9c862b3f0d5a8132c78098e83d53e5fc91441da423d818ecf381ae430a7699ccf0098e826d3e430e76908966e0468ff9]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 83 964 [0x7ab60ecbb70f56c3d962987a90070b70e1e5caf9c3d283afe1e546eda61e4c1e9d6f25ebc3d1addb879155e87a507a301e7c1e8465f21d30f360f3e57cf9f0fec3cea9fad5874f9edfdd7eabe7d626a4ba7879d53c3cd93aabe7dda43ccaa1d3]) (by decide+kernel)
def stopd6_19:=stops 32 [0xb097a0090c3f351b904825a90087453e85fa6d64c40096e920bf40a420819072fa89002431a2a7a7b612e091a2c25c3a34085a12aafa57a84369e95da3e8010a0fcd4c34fd6c09b244940919f3a826ced]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 89 982 [0xa1ff2c1a032cb5962f971ccf665ede99f9626e4298e4b19f2cf78cb67cb67cb571e0eeecb055b3c196ac37f419670e96e0dbbb097ae3395bfd7f9d9376c3c79f0e8343d78773]) (by decide+kernel)
def stopd6_20:=stops 32 [0x448013d488217d7ed288b2e417f0ca804b2e8fa50b3750cd4cc9ebeeb25f5f75005fa2a884250fa2ac2ae84c825ea483d51f428d950835d0e94fb6141ae2aef804bd4904da3ed41cd7488cbed865c0488fbd]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 66 988 [0x6b8ab16706eeeb3ab2a6f5c04b9eb9b169535cdab67d7d966cecbe4e73d7d979f37afb3b2cb66de84b8e1b65cba9b7a0ddddaeeed6595]) (by decide+kernel)
def stopd6_21:=stops 32 [0x151aea260063a51ae93bb063dac8a61060660e6ba898019ea46086ba4eec18f67928eaa31e59d643359998e866b332bd40c811f5d5531f5f7592fafba80c9d0290820641c17efd]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 110 998 [0xcfaecab425e7c25f19233b341a6de9d6754665d7a765d4e773e6c54273f597c4cd4dd4e79cff2ee7e5e7cdb3eb135979fe5dcf9b5364dab2834daba9bcfdb362da6d784916f3939fa684be126acf5dfd96a549b566f5cdf353c3a6edc725f35212f3e6ede72f5cdb3ebcbaeb9b]) (by decide+kernel)
def stopd6_22:=stops 32 [0x24e511f4c2dd7ecac6f2fd9301cecf2fd958de5fb2602bd9e5e32733a8010e6ad99d401473558c30cbb98a163f1af26ba898018e946106066ba899e8865d2859d543359998e866b2047cf4dfc3ea00478fdd]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 120 674 [0x1d12ac81c3de09bf81fcc1c1587f1021e30f781c3f788c1b7966b0fa20fb6d61f6407cb5b87eb07e707d7070f8a0fda0fca0f560e12f7eb0fc603e483f6adc3f483d480f8e0faa0fd6d712ccb81662f99712ceb35870533cb0a9696987e94a926e54937ae2599702ceb372a487e704b8be59c381a5854907011bb606ff54cfcb,0xfea4f243f8a596e1fd406]) (by decide+kernel)
def stopd6_23:=stops 32 [0x1914d6e8286b407aa04da3e800430fcd751447d44c00c761a5819aea257ab062ae871b059d889800131d7424ec86704c5992ba1c6c16767a29819aea260067a314613023ebad093a2cc8fd3024e50fdd]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 152 1015 [0x275db82055bba584880f1db21b9ef010260a20356eeedc4058763512081108010b4dfd2c67bf10123ba4f6080f080d07fd07fb080b080953effc3a594879fc2dbd2327bca52321f7f03fc8558880707f72b2ce43fe8f0904028b7100603fda59ac1e864100225820056e07ff5b81ff41fedc7a472c3fc83fb82ab961fd41fcd5,0x560a62015af960817080353e5cbd62005cf3620541ffc2f376e6b8e6ce95f275c9ac1b72df6f440b83b]) (by decide+kernel)
def stopd6_24:=stops 32 [0x1646026cc1930cd9f2ee447d14e064c88fc742850f40064c7e3aeb82ba85cb42029dbc531e67045d109911f9af047d17f7032c338ef24ccba019e886ba196cf525a65d44c015811f3d68e0521b4be8bfb032eb30f4326187d554530428fdd]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 85 1036 [0x16dc6e62ac5a545b982363c97eb4cb539fde9992824ad920d16952a8df9d1177ef6582dcf5e66d268b7d7659559bafaecb3bdf7d965f364dfcecbcf239065fbe832fef65dbf9d197cf4cbc8e4572ff741975]) (by decide+kernel)
def stopd6_25:=stops 32 [0x1f9520e066b51039c54f31c29e906800e64e884840fcaa78d7400c71584099a9174002187d6a23523e9e63857920e0e75900172d62207dd83cc70af241c1ceb20029dac440b0b7945547dc0d06ec98fa75e060590fdd]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 154 1051 [0xebd7cffd4da9fb52b9db4a749593ae448658b997ac5a4bc808ab19624c4ab36541a4cc82d46936a133212c03c2688d2b9cbcc495997537cf3dd01b529b1786d29e5db365469b978b4dd45a1bcd1992fe124df72fae66e2d66973e6ed9526b36da7e549b9fa9355a73eb99af9b511913fcf3269b59b2d21a4d5943a57594f3cf3,0x6647a6ba4dc9e3224f2c8c8d55353a6bce5]) (by decide+kernel)
def stopd6_26:=stops 32 [0x21bcf2387904121a095c1203d43f443cd3ccbae1d3423dc0c775510368407dbac9e20cda2023d9d4f2833856df0097a8809b47d1c798f0429732e8dab8326bb2207103f4d5c9f4f29e907072270e9e5800870093b5]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 104 934 [0xfcffbdb97504258759097e588970221d2c42ab5eb97af110a10a6a9ef21ee4220d09c888167c43f8dafe7bcb70699910f6974fa9ef2222421e5ac439ab4fa46c9ef29889508930891088f0877086108514bd62234222c2235ac445a3eb1b632d7f115632e6f91112d621c4221552eb0fb2da675f0443844189f5884f575fda24,23]) (by decide+kernel)
def stopd6_27:=stops 32 [0x29819ae8066a906375883b29f5f7452105f5f74320e5f512004f5f75216a42d46858cbe8a606d4b741216a3e8a6066ba015aea48dd458c627d0d340b34f61244d48fa56260478e0cff9]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 171 1060 [0x45d8461804608ff678c45f9d88bd08bb086516e311728c45b85eac1166115a1152114a116a1162114e11464bd044f844e84598458bb74045599c4338431844da5822bc22b422acec4508432a311321788a908a7073cdbb114a1146efd962284227cda4a5e82f3718da49444e844da58bc44c96f93de5885b5b5ff3e225d52f9b,0x46d9b4911ba11b21b6911b611b200f39e33832c46b8196232c231dcba66c88c14622e4db488cd02354234c233422fc2f96db48bcd88d108cf08cd3692232423143cfa674a7e87673fc466a5876d245e6e31196119239e3b67118e118a10ce10c693de9d67117a97d7b2c]) (by decide+kernel)
def stopd6_28:=stops 32 [0x14e2a41ad5f950019c0a163514d000ce3bc1baf265d4491c6a29c0cd3a1a691c6a2960b318d3a19b68067a9197433a68018e6a167098f4830336d44c011011f3d6909d15349f433a68018e6a1a6c0b38808fbd]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 131 1101 [0x4ca5929d76a488eb4fe82384237c236422c423bdae59fe23b423ac4d4b3cb64e75bce8dba231c5badfa08c508e76b11ae115eb7d11c611867bdd622a423a5c84db88a708e76b114a11cae42411469626ba2b964b11c6b7d11c2a88e16b9dd39f2cff33d139f2c372c1960cb26e65db0659ed32c46fabaca237c1ff2ea2b960cb,0x4bc9eb298cb232721223b4236c22cc4fbac47bb909e79bc5e411ea09893da411e611e2]) (by decide+kernel)
def stopd6_29:=stops 32 [0x90c0b2103e5d09b27d20e0e44c921069d0029ec181b0add9e9060e6ba898039023e7ad15a972871415aa447d301607a8c48519735d0c7575c0e7671d9ce7804eaa136c19b4dd0c29d3672ba8a70302443139d]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 73 1124 [0x907090550ee6534faacdeb1206157f6c889012b232658ce0dbcb0b19976c4818480a585fb665eba88ff6b0688fd6ba88ff08fd08f708e908e508dd7346b76488fb5bd6eb9bae4479b2f74f4478811f2d75d75d683bd2c8d6a69]) (by decide+kernel)
def stopd6_30:=stops 32 [0x4e21f410a0893e5d1c4e28fa112a1b556e193047cf2e83d58f48381810a3f2d781826d11f0e855d2f430e447d2d09963c04cd43d44f4538e881b4003ec81f9cba08b1bd0c0881f8eba09b60cd95e861ce3a112a01b926a206e07d8248413d9]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 122 1154 [0x136a62491cbd7506d9ed41a6e315eb013aaebd76f0a6b960b69f2d59b148355e0ceafcd3eaafa8530259e5b8b22d0c194aa55e935c7861495d72d58614d51b27a6e5755824bb2fa614a5539ab72e1cebd7ad068b4257430665eb92af5c9aeb41aeb65d41baea5f48cb7064678e17f2934ab126b33]) (by decide+kernel)
def stopd6_31:=stops 32 [0xa9e011f3abc0d818f037667a411dfa29768620d7672544fa18e7d37426d88ae092c0af430a6da1b69e066d0fa1bb0e3ead6c0a028136c19b1ed0c3b01f8ebc0d012053940c3826cf974140404d8fd1cf140c08224fdd]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 79 1169 [0x2bc6499d29c496eb9dc66aaf16a36b4f4de55edf20d574f96afacb97b74abc989dba4974f06abf6e957b74ab158e7eaac068b71baf5d45a4dae60db7f6878eb6e0d0e2d27e6a62ca612b1cb9534f9773bac9bcda93b35]) (by decide+kernel)
def stopd6_32:=stops 32 [0x2661661274d0f9e4264c053eaaba3a59b14cf5e07aa3ec06daf01281ea418050051f2e87a9047d08f4dd1441da423d818e206c791441da431c3ed5e46dd8102a7bd810a3f2d0f527d2181c7423d37430a74d9c41577b2bd053836cf9d4dfc83212a3ef6f008fbd]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 82 1182 [0x15fbc55315c9ef9b3f5e2a9d6ac346425c7ede47e5ebb7d72f5e4d369ae9a5259c8b4d39069a921ebaf966a4d4b19aab94e73f58e33a34fa649a8faad19aaf5c7c069273524a4409581a5949359eaaf0bef57d47e69]) (by decide+kernel)
def stopd6_33:=stops 32 [0x77ea02cd748b4be878ba6f28625901469612a25c2fa019e946ea5976ba1335f24a1cd1f4530736d00cf5fea49b688da867a18a82b29f90b353e945daa0b2ba8a6066f2019ca460c60874d0ff9]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 81 637 [0x17f12da87244b5a34912cecf89632b18d242dfbebfb896909675bd7f712ca12c6b616fdc5fc3dedfbab12c28f6e329d712be12ba8c4ad95bb571cb7ef194abf712b2b76eb4ff7b7d412a6129e12ae12aa15d7dea254d557ee2544253d5]) (by decide+kernel)
def stopd6_34:=stops 32 [0x917a8818c0a6066ba019ebfd4435d0cb57a99235db49593ea618cea00a33d7dd77eac28d7433d7d7dd77e9828d746153e8a60e6da019ebfd4a36dcc599ebeebbf59166ba1b6bea074dd]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 105 1189 [0x8b079131e131a131656261c26256e31fffb80dd09875b130a130612fe027e130612ee12b21ffc609596ffbf80a1098177e25fc25f4025edbfc6004d45bf74dffbff01e65fc4b6bac912f26fc4ba84b7815fb895d0977095b0973096b06bfb80e7097554004e807384b9b3e25a402742594ac73e16fdc4b884b6806684b7aa19f,0x2d899709955b4dff899373c4c]) (by decide+kernel)
def stopd6_35:=stops 32 [0xa6106065001ce8f81620f4830735d00919e8a7a724fa29819aebed4033d7faa46ba166319ec24885f445dd0c3ef2d2198c4faf043da797d7821ed709f4830735d7da8010e8fbd]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 152 1228 [0xcdacd8694e97e9bea1ea7eb3eb4eb8e8e65cb35f73d59565fa9809d575f0073bdeda60d4eda2ddff31a74adad2146ffd75f23d16f3c9a47b5bfe0afdc9f4af439fefbfc7ef6ebcff7b7cff72dd79fef6e9bad25d36a0eaff537adb4da02840d16afe5fcf85bf79680a10bfa363aa373f99b5325bcfcf31474ae5f3afeb0cc9b5,0xd6ab75e60afdccf51b5b6fbab46eb33dccdbaf3c]) (by decide+kernel)
def stopd6_36:=stops 32 [0x1d2b5d00cf4631335d28c5013ebd437c821d08753e994a837c7f427cf9d42651e17d12f74de61dc7ebfb45106ba11e818e9f7033d14bb43106bb393c0fd741aade61d47ebfb433052dd1c41b6844a6e74fd]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 51 1256 [0x277c277cef8bc0ad85e2764afddffafe275d6f5e2775189db2bf7cffb9ae9e03cd6fdfbf57efef4fd74f4c4ee9313b64eddbaab1013a0b7ee02855]) (by decide+kernel)
def stopd6_37:=stops 32 [0x1032c28216e2dd090fa8fa10a41ae8fd97d08509f187c2ea822f147e6559f510522c8e65d0df0996eb0f69f437fc3758794fab3a41414c0c11ae843909a3e90510e8e6031d2b2e90995e8018e6ac988197453b2805010fa6a4183837d6ebdf437c27c84cfdd]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 24 1263 [0x1e34812b06f1d9bcffd66f169351a6e6dae79a6544c]) (by decide+kernel)
def stopd6_38:=stops 32 [0xc1d8f482c0021471f87483070fdb2e943b3d1fb3a967508556367928767a43a4f697528771d7e54038e8fdb84f6eaa16611c7421d5740042b5a841fb187cea10e5f4f31c2b6800856b5104f610f9d4e9c9f4a1dc00e065b4ea618eaab19747166cd0856410fdd]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 63 1269 [0x15baeb9813b01e37bd9a2d1f7d4032aa040c352817f09af9e040d504ff06802b4010301031fe545f5d7ac1a078c7fd47de2ec6a7f9ef3fc08180818aed3aeb01f6]) (by decide+kernel)
def stopd6_39:=stops 32 [0xb2285f62153d883217388147d08f6044b2e9059d7e5403816611c7421c62aeb86da6197471674d40a09fb0d761fd3e8066a48ca59d4830735d00ad47f4b33a84f9e66d55b63d2050ee3a11ecba28839347143b4e842844b5d30708bd]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 81 1270 [0x9e22854284d6c9e0812913cbfe0bc01dad628240a070f3c440bf8d628447f8a0f0ed005683fc141e13050681079e040c06d140e01da468a0b6b1412140e075ebe1ac5028de09fb0280c280427f404ec09f15435dff]) (by decide+kernel)
def stopd6_40:=stops 32 [0x4438b4a0a2d3ebe0996ea392837e83ca9f45303095b5d2d14fa185d5ae9d6a7d14c1cdb4a27633d2cf42594fa15229b69d5a7d12b66c60548de800830fcd421cbeb26207c10f974521040c8397d009e8c44c2e6fd]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 64 1291 [0x149e03cc3ee2e6e1b530dea1beb4c57eccab2a0ec4c1bf19604d3fc1b577c5e4d02763680ed54370a4f4c1a13c55d49e3be13c]) (by decide+kernel)
def stopd6_41:=stops 32 [0x1c3368010e6ab186283051a41aead0afaf0505ed19f5f5d13eb6d20c1cd7400a0b1e866da004e59e9d7a16aa169a7d20c0cdb4005e843e3d148410320e5f4027a910421442442d3112fd]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 58 1296 [0x1d8cd1daec86bb25a5569afe2d770680f31bc60d0dc9a0284bfd730079840ad85580f31503ea4ea1bfb81350ba698526fbab2b9e72f]) (by decide+kernel)
def stopd6_42:=stops 32 [0x84c8811769c087408aa7d0c150811365d3cc70cda39d3400865a9c4c28fd34c253e8066a98385ba922a7d14c1cdb402b50ff48dd4ae53eac61838cba1c2599d593101c65d241fec3ca0dd48c5168d0d750cac7e84a078fed]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 81 1300 [0x11d1336c1492a2e452785238526b58a4f0a4d675346498e4c6292c291546c945248523b58a457d93474bb8a4351f2290c6d720a4102b14821d78a3f3b8a3d0a3b0a3f0a3d00a3907b8a3b028e4ffe3dfe3051a851b851a8013aa4273f48c955fc372ab4e3f795]) (by decide+kernel)
def stopd6_43:=stops 32 [0x64c40d1810518cba29839b68067a31415699974530736d1031add4c2d116d3e89a8c4f57e6840c160e0f0a768a5060a83089b2e860b05555b4e0e147e4d0c153d14b003838fc5a182cba707243f4d5a547d14e9a00e0c3f3521508fd]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 68 1320 [0x44480fb6b02762264095812eb3faed80f32b06d47706c615566bc9649a03cc6eef503ea03ea37cfcdfdc079abac0798097a3025e8c1aed56541b4da6255bb6db4cce369a906d372ee8da81b953720dadb]) (by decide+kernel)
def stopd6_44:=stops 32 [0x410320e5f4027a910620844c8510b212450911a425b1168fa3c2d141e74ed14d001cd0fcb43750f4734487e9a8be4fa29d3400c7358811b6843b441c2a7d3ccda39d34008687e6a42e8fa99a0a3f4d45d08fd]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 79 1327 [0x3dc09ab5e993c1a6df75752787bcbcae64ff7cc9f5cfdc9fee4ff74d3268375b345aaf5e62d56eb92c8b9f74c1aee6da91735d6ad3fcff03c6a9152acf7897ea0d26a752266a3aea26ac]) (by decide+kernel)
def stopd6_45:=stops 32 [0x449a7b122911e2d68fa415f14182ddb6923a3e28005bb3d46342d727d0149ad420a48c3e750872fa798e15b40526b510a18128dd4a3d3eac55230cbbf1816e59b6a30a7d64aa481ae903a7df8bb540a4af508b4e812d14fd]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 82 1337 [0x6b1522f7e7ebd604d42e07d403cc5151a15168e6bf7960203ec02a3dac546aa7feb03c6e79efa87bc544aa0a8b541512054381dd43de2a1d514c54281506101f609a6b01f6a813b025d012b02a142a0d501da0157af]) (by decide+kernel)
def stopd6_46:=stops 32 [0x160f6a80828b273284397d3cc70db4c686ba39e9f50686bab56852688ce9f4033d24212cda65ac00cf4a30904bb368066a48a45baa32a2d4a7d006d471c2163e75208197d009e8c4108510b2124502d6fd]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 62 1353 [0x2f9788d15a98cd1d803b4ed086c79ad5d75a6252fb81b954101298d75d601bc4fd75f75604fd72fcf5a7527ebaa75f71727eb]) (by decide+kernel)
def stopd6_47:=stops 32 [0x42d09551f5422147e5a57a87a29a003941f9690da1e8e5090fd34aed3e9e66d1ce9a004283f3530d5f5e126cceb71431b2368024a0fcd5b23e8a5b8236a051f8b513052c3158f450acb0e1829839b6a260060a5b046ff31eac5010fcd]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 65 1196 [0xec157e157e05d837eee2af40ab50abb02af42aec6b8ab902ae40ab77bc5dddc55a8559855b855a855982b18ab10aaf54155a15561552762aa4262a9c03cc98aa502a9411c791d4]) (by decide+kernel)
def stopd6_48:=stops 32 [0xcd4cc9ebeeb25f5f750207897dcccf5931006bb02ac32e920996750a365420d743a53ed8506b8cba4bc33ad41cd7488d3ed865c44c584bd004861f9a8dc8441208740e8a7db8599b593101265d50610b0828fed]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 31 1376 [0x3b15d4d7a803f5536d4014aae7ae6e6df64de3dae69efee601e7b]) (by decide+kernel)
def stopd6_49:=stops 32 [0x28c27762d6b15758ab2d74f31fda29841819aebf35fda39aea260067a91821974f3a6942ceaa19accc81874f2b68a7071674d0cd66657a814c98803c421f17453072ed0d72858ff5]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 96 1384 [0x71d3a2bec02942b6c2be42b6c6fdba2b6c097404ac2bdc2bd4061ddfa2bcc2bc58fbd3a59cd95277e82bcc2bc40aed01870aef0aed0ae90ae70add5457281a2bac2ba42b8400cd0ae70adf0ae51673654fbc456e80c385a4d15c615c215be36fbc570815be15ba15b62da409d8b492de73e5ac9345a6d15b2762b5c2b55502ce,0x2c142c0c5bb64c80ed0b01025d012b0aff28e8afd00ed63e8187025d012b018]) (by decide+kernel)
def stopd6_50:=stops 32 [0x51cd5630c32e8a6833473814e0e6adcc50b1f8d7935d44c00c74a316bd912ac20c0cd75133d10cba146e9a50b3aa866b3330e8a7071674d0cd64c7a2983836d9b5f9a79951aea26004010f9d]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 89 673 [0x58b030b1d0b1b3b058a8553858cbde2b840adf0ae50ad70b176b896538be7586b12ea0a964c58ab5c4b22c4d02ceb89675c4b298add0b116b15ba15aa161e22f912e60a9215ba15b6161a056d857c858485839dc4b8aa2b6c27946e279c27946eb9cc1920af70b0b49f2ef48b090af34772b9c8b070af102bb42c142e7225bd5,0x2c6c2c142c7c2aa4ef]) (by decide+kernel)
def stopd6_51:=stops 32 [0x16767a29819aea260067a31898235d77e8e29448c29630c057b174265c7859d94f0a66d78cea2883a6ce2ccea38c1d2cda39b345383913814d006ad1c91d35c3368e74d0021cd5b3757e6ac0858fed]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 82 1211 [0x28b33015b1bcdc5d8b3106b0015a05978758b2f26ec165a7629eb02b64c5deeb23ff37f04f28df58b2b0b2909e70af70b270adb0b0d0ad909e50abd02bcc2aecee2afc0bb15e215661646760b110aef0b253b8ab90b236b15da1642762c5c2c3c2bac059d50177]) (by decide+kernel)
def stopd6_52:=stops 32 [0x19619c7792665d00cf4435d0cb67a92d32ea260060bfb032eb24f4304187daa9a2651f403032cec527a0020c3f35087288fa898018e997b225d819aea257ab062ae871b059d8898018e8ceb0e24231b0e29dd301038cfbd]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 96 1434 [0x2a4d4caa916a6154fd0a951354c09abdf5fb41b516fb4027e0d672483ba8576995da7add954686e71c9ef0a8546bb054a5680a946732569a53a77ead3d9c52334e392a7beef6a2b73334f38f7f358ab]) (by decide+kernel)
def stopd6_53:=stops 32 [0x1c1b6800830fad44043a3e9e63836d00102e4fad441c5a3e9060e3a76ba8aa8fb81a0dd931f8ebc0cc4ceee447d14e064c88fc742850f400670e9e684384c7ecaf04706757e6a63cce0974f31c2b6884c88fcd7813e864c105fd39d]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 86 1451 [0x5aec36e64ba136b980d05a136b98279022913759b75a361a99e13874e79a74db68ab168fbaeb16e60ad2a17ffa99a817f6b7701a0b4e99c1e730e892bbd7da35dd677d87448efef1d82dcf5d53]) (by decide+kernel)
def stopd6_54:=stops 32 [0x10e071fa6bc10a5cd74f2b6881c40fd35727d7d69e67ae14b48383913475fa53ce6afd2b87357e5483819ad440e7157d69e67afad70a7a41a003993a212103f2abf34f2ae8018d2a22126e843c30fed]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 156 1471 [0x2e942e9c2e6c00a11df20ba50ba10b9b1ac5d185d0813c27129065297d35eb05cf85ca80bfb58b9d0b9b0b990b970b9512124fceb3c671391716a9e522e44f7b97a3ec5c985c885c4b2f447dd577401423ca45dd05c985c885c7b2f45c58f4929bbb8b8d0b891b8b873b97522e2c2e2407acc705c285c38ba9170a170677f795,0x8a42ed42e6c2eac2e65ac5c788f92724ed9c4645c69dc5dc85db85c685da85cb85d8b582290bb354e8bb16ba9d1762d621b8bf88bad3defb175e175a3d80a102ebc09c42eb42eadac5c581a77488ba50b9d0ba97b1712174a1746173ad72fbec5a]) (by decide+kernel)
def stopd6_55:=stops 32 [0x34d02cd3d84822e4fa00639a859843a9e86db0ac5860a118e8afd9b4420087e9a57e791f56c59b440acba69e53814db495d3ebe0879a79975c3a6847b42031dd54f1066d1011ecea79419c33688f0aeaf821e68e0878fdd]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 101 1501 [0xf185673eb53b98bc13864ef93ffde2061d0dae65260ce67bd0e910d9f6557f669b85aafe8d3777f6ece8ad1aab4dfe998ddfdbafaee08a443bafa6e6e3aeda67a864e6126eef9fb40c39dcdc114bff413c88774f4194a30bef04f2068bba92d2fd7742a72e9e5d030eccbf7da09e55]) (by decide+kernel)
def stopd6_56:=stops 32 [0x167098f4830336d44c00c7a19d3400c7350d36059c451e80117087e6aaca5f4530335d00cd520c6eb103f50290820641cbea24009ea4421d489d489b4fa00229e8a6066ba019aa46ea43a10e30fdd]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 91 1516 [0x1f3a0dd6541a7fa3b3cdaf3fdc5e0d3735d16bb99883cf0206043fea0d4cdea078c7fd44d356078c34ecbec70e4903c60ff1581e31fecba1f535179fe078d6c5e7f8b43777a8b53b3d46e627348b479e078cc3a6d11a7fd5dea2f]) (by decide+kernel)
def stopd6_57:=stops 32 [0x5ccba2883a6863abae073b38ece73c047551012dd0c29d36733a8a7032270e8a71520d6afca800ce050b1a8a6800671de0dd7932ea248e3514e0669d0d348e3514b0598c69d0cdb4033d486ba19d3404208313b5]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 130 1514 [0xebb817f0fc725b49852219396c8017f0300cee2fb42f7c7fbac604b5817f02710301c1ad0d9cba417c8600aa7417e617e217d617ba180ad6300c30042ffc2ff471c9e3287ce5f3adf75dc7db7ea4e9adc7417f2d62fa42f6c9e1e8bf53feeb3717f602fe77762fe5acdc5fb80bfb584cc8a7a2fd587aee2fcd517e6d74faa3b5,0x18120dc5fd85fb9dfda2f85addc5f389f75882f90c0f0c0d3b181605f2017c9dc606b58c0b3bd3ec7addf58be51ef596]) (by decide+kernel)
def stopd6_58:=stops 32 [0x4160829ab43080a23e1d0aba5e861c88fc5a132c7896a005103f1d74116a7a41a0c39c74225403731aa45644dd20e0e44c921069d0029ec181b0add9e9060e6ba898039043e3d89f488fa418391a421f01e118c045c28fdd]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 75 1544 [0x4d06bb16abc1a6d101a2a95cc35a3f3a2c83435a41257d8342c35df402aed6904e8d2edd7aea0dd75d684488fce8d2ee3cd690494fa09c55fbad580fb6b4ca694cbac13e81debd60dd75]) (by decide+kernel)
def stopd6_59:=stops 32 [0x81eebe431c3a3ee067667a29b6d4f0a125b092422f50d1429f5d7657a18835d9c81b69513c206aa0d2880a1f43761c7e5af034063c2b6861d80fc75e0680c0e9cd76027d78b747047ab68630408965d1e14428fbd]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 106 1285 [0x370abc61a840ab9dc5e08619bf5918621f78c2b7b813500f37eb230a5ee04d5af762bc6178606b5abd6ef5bb4c605b5abd3166257eb15ea35abc5638616b5e2afd6ef4fd6af14ae18561852b6309c306dac02be2fd8f653d6309c98c256b76305463b18c253b4c611858a93fc641bac610856d8609861193162ad718c217babb,0x3ef185a1f7f932230c498c]) (by decide+kernel)
def stopd6_60:=stops 32 [0x51801af0c31c90fa7c5285671fcf2384de39678850028cdd62180c345f8a314cf5e20978f0a3ec06daf02283c241480d75fda11e299746dd8102c7bd8538b486071d08f4dd0c29d3671055dc0cecaf424e0db3e750c61efd]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 71 1564 [0x1dc5a00d07716d4a5a8034177a83edd81bebd76f04f22bd27e41a057c057cef1d49e9f6af146eb02ae15a63b0d57ac06a412ef547e412e81bef102561694724d56d7313]) (by decide+kernel)
def stopd6_61:=stops 32 [0x457a27d9133c56a7b20466a43a2ad2f99aa23793f1c67c00d1943e6eb663f8d1ac57e2a47f1a3b88be29401578e48d3cf26f1cd3c00816d3e6f14e3fa35999a0cc51b517cccd41868dab3c5199a5f9c5dd1ad4186e7998a5f14c0c18638fcf]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 25 1572 [0xac025e36bbc70a2035dc1b506d409781a04bc2d26fba8b73]) (by decide+kernel)
def stopd6_62:=stops 32 [0x8037fd4e6ae812438cdd2fee7badc87f79e99b99ba3fdde95b8047340a238d2fc7238abf1661fdc15b8011e8fa5c72dba5f471289dd6cc37d61469b8018f45138bc5887f00519bac430476afada87f70d9cc12f47cae20b653b8a41c4cefb]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 39 1577 [0xecacd117706bbc72a4f06680a13b8b5da31c07b221b1cf7df8341a9958c770]) (by decide+kernel)
def stopd6_63:=stops 32 [0x4443c9f4830735d00218d4530335d1099bad65f5f7562fafba617d7dd64bebeea04b097103153f046a052065f4027a91042125f62ed3d8b948b71e35f62d47f33720df]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 68 1579 [0x238e0cb16d45a199b63ca950658c6043c02350fdf82ae592c07e82580a51bb69abc3f1f4c10687d58212eb2e5e022413e5dbcdc]) (by decide+kernel)
def stopd6_64:=stops 32 [0x50eba07c31e7d6d6fc7f402eaafc6088bf1ff615c0a946f24a361f33be6cbbc5e8fff85d52f885bd5dda5bb1fa288336e037a1823451f6d690d47e861ccda29841819400731e9060e48d77917d14c0cd7402b508d4830ff5]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 53 1581 [0x33e02951e07976f018d618da57cb1718da57831ac319c0cbaab360c690c654b2a151572c18ce18c618ca0633863284259fece15]) (by decide+kernel)
def stopd6_65:=stops 32 [0x202a4f8ddf6445fd8c0a94c28f93df704ef6b62df19e23347fd85582a5378a40c8eaafc6588c9118e3f9d9944eef9fb15f0a953e31504ad5fd881525bdf2c187caf1869b08c0baa361320a942dfa6c240152df]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 47 1581 [0x6378413a80d4571c5621e0fbc42288228bde29918029c118ec63007d830276009d95d9c052801da]) (by decide+kernel)
def stopd6_66:=stops 32 [0x6c6054a678a7033e717d8a0015230f8de16c5be36446b8ffb0a2054a6f14818ecd5f8d51fc40e4a1f2e4081e541e12b4082c140ba9e4085c14be791c26f103b61f4f8d31fcf26f10382a4fa7c6883f907073e704accb8011b0fb7]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 62 1592 [0x69345a6d068b75db51baf1b5e7d43287fab8e2b01a2d26a76d36854689b37ef2dca953686ba68d49b5d72d8e7b1a8944]) (by decide+kernel)
def stopd6_67:=stops 32 [0xa2d072506fd07951f8a12b63e5a28fc30bab1f3ad27e29839132f8ddd887e1528851f179459001c94045be40dfa0f2a3f14256c7cb050b449f8a5001ccbe36c9f919ec53d14c1c6bc005499c9f1e8e4a0f2a160a5fd8a1c15290fcf]
set_option maxHeartbeats 0 in
theorem stopl6_67:stopL6 stopd6_67:=stopg6 (stoph 36 1591 [0x43c678e6b81294735ab42a252b1c18fa01fe8176dfbb6fc18f62a4b1]) (by decide+kernel)
def stopd6_68:=stops 32 [0x3a0a6daf0bb8ad840f93e38c778e59e2946763997c70a3f14a2891ca5e2b634f33b2db4144a7e5b659e876f8ad8d3ca2496506769f92c9daa5f0992ee29839b6944ec67a5b6859e84b2446676a9f637d37f430548a6dab868756672fd]
set_option maxHeartbeats 0 in
theorem stopl6_68:stopL6 stopd6_68:=stopg6 (stoph 33 1599 [0x179dbf156034758b4a93d5d73e500948de2986f137a9b8ec53]) (by decide+kernel)
def stopd6_69:=stops 32 [0x42801466eb10c088a5f8ed228b2fa133d13d5f3c207caefde29030e4a5f8eb5f702764fc51de37f893ebe8081c37e9be00df7cf16b8e1c94de1887952ff412b6ba882292f968c74a3ef617563f1ce37c30bae23e5d3ad8e547d09963c15b0fe7]
set_option maxHeartbeats 0 in
theorem stopl6_69:stopL6 stopd6_69:=stopg6 (stoph 29 1602 [0x29401adfa65638e260daeb159bc13d6a61c1b50]) (by decide+kernel)
def stopd6_70:=stops 32 [0x10c9ab8dca15da364ee03f4c3e370d1f682953c81086e83052aafc7c88f71fcedd09349f8ad9dcb1f4431497cedd09345f8015b147c3e49a9102b679049a37c4197002b650f9bc7a8fe2b6b15f8f31fd7151e53f8f10fe0040ca9f1b8a4774be22339778ef7f]
set_option maxHeartbeats 0 in
theorem stopl6_70:stopL6 stopd6_70:=stopg6 (stoph 48 1605 [0xa25068e7eb9f1dc782ad58021d1c168031d1410695283442a21e4bd7c10771e471]) (by decide+kernel)
def stopd6_71:=stops 32 [0x830336d0017a4b67c7a2903189a2fce20d5dfbe025f1d3940ca9828224f95c311888a4be11687e29a0019c5f90c65700ade1246aeb92fb853720b001038fc5f22bfc262778ff588be0263178fd2be019ba65182cc322930fd7]
set_option maxHeartbeats 0 in
theorem stopl6_71:stopL6 stopd6_71:=stopg6 (stoph 38 1608 [0xfa81b536834db50684d1364d06835363b2a31e02a577f1c4688200da9b]) (by decide+kernel)
def stopd6_72:=stops 32 [0xa0cfadeb923f8a0ac57e4147f141b897c67c8913ea0f26f00204e4f9bc8187f0cdb4009cb3d5c743af33d4fa77a5aa82d33bb40a2d54bef13b9deb051050305e9dd9f279698e57e4047f3c8e1378010cdd62180bd4be77a85aa85a687764b6fd]
set_option maxHeartbeats 0 in
theorem stopl6_72:stopL6 stopd6_72:=stopg6 (stoph 40 1613 [0x22fe1c18e00f3543729bd306d49a0d068b6b9c70a2099181b89bc079853]) (by decide+kernel)
def stopd6_73:=stops 32 [0x3c5b547709963ce940f9d642d3a118a3ebca0d5c8c482284041aea5f79416b8e23145f79419b918a195a243f79419b918a3fdd419b99585f801038fa2ef283575c9258860b652fc84afa40867c87483a5f19f47e2823911f0f8cfa13e8bf0028238f9f]
set_option maxHeartbeats 0 in
theorem stopl6_73:stopL6 stopd6_73:=stopg6 (stoph 38 1303 [0x1df5eb0a327cec30e99462a81d6ee7c523ac77baa758bffb8c9b557f077ac72a5]) (by decide+kernel)
def stopd6_74:=stops 32 [0x3be4753d8478f6a246c620c2201ed57d7447f1edb0afc8c89171fc81be8fe591dc57c72e79f1f91507e0057d4f8e5cd45f002be30f8bc898fe2beb15f9111fc57ee25f784cabbc878fe8fa392f89d84caef21a3f89df84ee291ed0b963917c00c66ec91015f00276a0fb7]
set_option maxHeartbeats 0 in
theorem stopl6_74:stopL6 stopd6_74:=stopg6 (stoph 46 1618 [0x37fce1ede7ca0c603b401e079f287bbfe2206210251cf7cfbfe20ee3c06d4a27fab009d801da]) (by decide+kernel)
def stopd6_75:=stops 32 [0x69d3ac53401aac7247029d2c00c73388c1759c23d408aa7b3ccd639d2c008719a614e96c9880e303e5b148197b009da441882113216424bdc94a769b6924e89b2924a92469242923e1defb]
set_option maxHeartbeats 0 in
theorem stopl6_75:stopL6 stopd6_75:=stopg6 (stoph 81 1619 [0x33f06f9d26df3e7d0906fa322daab7d19f4a438b7d49f566a2df567336fa93eaca37d6956faf21edf3ab0e4d368099f393d5d55f387b7557ceaf9f30f6ed87af384f56af9d5fb6af9f30f6ce7d757ce1edabe7]) (by decide+kernel)
def stopd6_76:=stops 32 [0x3053e624c517d61664f00cccc981f1f5d30fe79a78063e5167b02776b6ba257c530734fcc8181f1f92f1fc520e5bc02664fd922023557e4b449587f0a320d3c3a4b7f860d9c79cb7a024d3c42d37b6567004941f53b06cef]
set_option maxHeartbeats 0 in
theorem stopl6_76:stopL6 stopd6_76:=stopg6 (stoph 28 670 [0x7b018c19820a960a920cc660ab14c8e641e401244f22ac03c]) (by decide+kernel)
def stopd6_77:=stops 32 [0x3ca00e18bcf327801030fa2e798e19ac008601729c6641072be013f1897c0081ff3e374c34e8619109879d2ff04ee98f2cf61c10987fd17c032f10d3c32d97a4b4c9e0181975981f178040cb3bf47e3ce511bc03063f26657c32c54f30c038cf9f]
set_option maxHeartbeats 0 in
theorem stopl6_77:stopL6 stopd6_77:=stopg6 (stoph 35 1632 [0x3401a541a21e03406d44fb69ee241680373063cd60ec4cdc]) (by decide+kernel)
def stopd6_78:=stops 32 [0x203023d80a3e4f1e7c08fe016f09963c60cdc69c2fc00a207e1e116c103ce4fc2254037303e6f26a3f8e5d740d3a0f3a2f8a680067170a16030f8ddd7e0063370b323d43f60562bacf3bd7543f9060e3cd3d722f9e71c39390580081cc1397]
set_option maxHeartbeats 0 in
theorem stopl6_78:stopL6 stopd6_78:=stopg6 (stoph 69 686 [0x19821d698591058d0cd16b0667819a6019a2d6162433341442c2b580ccf0ccd0cbf6b0afa199e1992199ad615ec510af28e143fdd6900ad61996f782b8e66332432f49d4663897e4d7519921972d75]) (by decide+kernel)
def stopd6_79:=stops 32 [0x1060e48d77927d14c0cd7403354831bac4093493903c9f4830735d00218d4530335d1099bad65f5f7562fafba617d7dd64bebeea04b097103153f049a7d1a793743f78c181a71440fcf]
set_option maxHeartbeats 0 in
theorem stopl6_79:stopL6 stopd6_79:=stopg6 (stoph 55 1632 [0x33646c407d930671866f8670819c619c20ace09b19ae36032c66e8d8cdf0cdb06c66e866d843c19b2066b84c3de33544fe0056c1b37aede33455]) (by decide+kernel)
def stopd6_80:=stops 32 [0xb8964eefaec83853baa49201134051860abf2823fd411345f14182b3c90aaa6fb81c280a34b85dc530707fb6793f41711ee483fe31f3aaeca841c6cbbc9e8fff844d2f922634ef2763f451066dc0cf452830e66d14c20c0ca003824cfbd]
set_option maxHeartbeats 0 in
theorem stopl6_80:stopL6 stopd6_80:=stopg6 (stoph 34 1645 [0x796aa49bcba79c097b2f9035e06e60e01c38339dad5e0ce70ce3032ea0ce50ce16b2a6c]) (by decide+kernel)
def stopd6_81:=stops 32 [0x28c015b87fa45ae395f0057286e2830567941554debba97d13001c53eb03055f5dd0bb61fc38d82ce718fa1c95f84d3d130031f25d3b660e0b79f5d4391fc44c6f983828fa7ca28fe29072de01152d3f588605c55f9437f]
set_option maxHeartbeats 0 in
theorem stopl6_81:stopL6 stopd6_81:=stopg6 (stoph 69 833 [0x3b8a3f033bdee33b4311c28f428ecee33b4146768051cb07910faedc77034880e33a46e068f0ceb1bdb8ce94607f76e7b0346839b878e16a21c6a1f5caababb29c321dd887]) (by decide+kernel)
def stopd6_82:=stops 32 [0xe2e4081554be22a8fc4089a23e1f7422acdc305420b083838fa5c017e22a913b9cc897c455320e704ee2903184abf28e1fc53083032800e63720c1c91abf24ee298193357ac1c29dc02efa3714af802454dd5ac7fdc1fef7]
set_option maxHeartbeats 0 in
theorem stopl6_82:stopL6 stopd6_82:=stopg6 (stoph 89 1655 [0x2d3fd4f9aac4e5324dcaa72b93fe5050741599cb24ff846105cb64f6ad49ff0a3afdb974d733ddd7ad56272c932d9cba45bef9b97c9ffcc27db98cab32ac4393406aa112b2e389b069b67acb3d87fc101a545b3cb55e4dd5dc]) (by decide+kernel)
def stopd6_83:=stops 32 [0xfde72020310aa8df14182c06113447c05060b0f9c78adc00bca022ce205545f80dc70f8dc5e4920aaabf2960fe29a0018e0c4e17148195f005b90aa44ee8769bc3f5b68a6063908fa7a1d87f4813d672208c9f36860a0899e57e5247f102f2df]
set_option maxHeartbeats 0 in
theorem stopl6_83:stopL6 stopd6_83:=stopg6 (stoph 77 853 [0x1b8ce706c5261c3d7d21d4e96714aa1a0a771a0a116ff581b0c33ec1b0433d5ec672835f867b835e80623b581aec1ae41adc1c65f86718529835a86819dc67cb58ce106b30d0108d030d0102c681868099e58a511b19fa0e33fd18cfd070e33f56f1c0d620d62149e149a0e33ed5]) (by decide+kernel)
def stopd6_84:=stops 32 [0x7dd58bebee984fa29839b6806662ccf5f75dfac8b35d0db5f5f75dfa80b35d22d4b09713e8a6da01433d0c54fd793e9aa8a43c2bfd0305ae8bc8a45fec226c7d374830bca044e722f9c0f3c07c3b0c22788fdd]
set_option maxHeartbeats 0 in
theorem stopl6_84:stopL6 stopd6_84:=stopg6 (stoph 72 1666 [0x21c08780a5dfc3f7e0ac11b6e0d368ab05aad1025201f6a803f403ed5cf813b009d2b007686dd45a04ad500528a812b5409d8076b3eac02761b7ae2ad357701e60e50e512fbeb]) (by decide+kernel)
def stopd6_85:=stops 32 [0xc0af430a6dbe13e861cdb42253e8a6106065001cc7a41839235de49f4530335d7da8067a91ba8598c67b117d7ed3cbeb84da41839ae8010c6a29819ae8067a21ba865a667b58bea6bc30ff5]
set_option maxHeartbeats 0 in
theorem stopl6_85:stopL6 stopd6_85:=stopg6 (stoph 89 1673 [0x35abc56549aac02761b66da8ab869526eb21b521a04ec203ec980d568b4ce3850206a94ff03720056855b341037217f16cb44dc1a2d007686d80284549b9fcc5a1ff9883af854ff2aac08180818]) (by decide+kernel)
def stopd6_86:=stops 32 [0x1784725f09920b508f5de53c7f0b50894ee295f31533f43f14c0cd5cc558166319bc40b544a697700319b9e4ee41420732b98ab333376459ab86daeefaedf74016ad5ce3cbb802ccdd922037c2d6c2770994fa28836d08fbcfd]
set_option maxHeartbeats 0 in
theorem stopl6_86:stopL6 stopd6_86:=stopg6 (stoph 54 1686 [0x3b973eac28dffe78ab2834b7fe3973e1e7ea506b7e2d26e7cdb9f0442019aae7c0528066aa02959fcc1adf80fb1467019aa8b55955639f]) (by decide+kernel)
def stopd6_87:=stops 32 [0x20d1f998f997b64c40d0d1f2d8695d40bdce40895b41e4be18a34f302f6afaf28fe805ed5f9591fea25f0c49a7fe17b57e55c7f4491487897c00a63e792f80102627c5d78c7f13158afcaa8fe26214697de0e9aef2a63fee43c9dc40e1d33e57252a2f7]
set_option maxHeartbeats 0 in
theorem stopl6_87:stopL6 stopd6_87:=stopg6 (stoph 35 1693 [0xaebf58bd9780fd46e80a547e944abf8ee396ddc1b55fc4a183a7473debf1e2feee5]) (by decide+kernel)
def stopd6_88:=stops 32 [0x3cd3c031f2869a7aaa95f14c1cd3f32061f64c401e2cb614641a787496ff069b3ca27e80934f10b2dfb8d36794a10fc929b2b392502667ec6d91dc012507e4ed91bc46c9283f138a1595161a54f24a1b388d8b8a3f0dd3489427601a0c3f3338534fb]
set_option maxHeartbeats 0 in
theorem stopl6_88:stopL6 stopd6_88:=stopg6 (stoph 79 1625 [0x5b52ae343436dc8d4b338d2f0d0b5b9235256ecdbd236fcab8d095c12351cce34d4341c03f40295744dd33754f3ab27dd73764ddf21ddebde1378c870f6e07ac1ef39bd25de070e33f56e076fc438d430d3f0129032ddcfae350434f40ac196e1a8a09fce350dcf1a82a87]) (by decide+kernel)
def stopd6_89:=stops 32 [0x334f0cb65e92d3278065e906dac32eb1a3e2f148195f95f4009fbfb8857c32d3f486f8e58c4ef28a21fda69e00d31f5e32be4181962a7871b0031f19d34b6cc2f2a162182634bf291fac34d3c9bcb21f806666468f9f]
set_option maxHeartbeats 0 in
theorem stopl6_89:stopL6 stopd6_89:=stopg6 (stoph 74 1671 [0xe9deb2356d7b4def2356403757d48d572be780d555ff0a5f92354c35441d3bf646a987587bfa53bfe407d2157c0246a8807d871d81c3e072353c352c1ce4f578248d497bcc1646a686a38026a0252c1a46a78b5c1a46a68b5]) (by decide+kernel)
def stopd6_90:=stops 32 [0x48afcb0a3f00319b8598e6a1f9829a6d6332790bb6e11bc83071e69eb897cf38e1c9c8340071a3e9711290dcf28038347c5e22521f9e34f006861f4b881cd4beebf00207ccf8df21a4bf29323fe09dd31e69fc0d25f43d4c87e01978855a1468fcf]
set_option maxHeartbeats 0 in
theorem stopl6_90:stopL6 stopd6_90:=stopg6 (stoph 124 1700 [0xbc25ff235b463bad4f46bbb0091ad64fd33dd6358dcf1aea1ae61ae21ade1ada1ad6054266802536033af8d65605235a46072359c0d690d670d6318248d6560b3ef06b086b2b0691ac606af86b086af8c2242e13385482bf066ba98d5d0d5973f0b9c3255ca6fb86c835de355461d2ef005686ad86ab8162b0f91abac426a1d3,0x39e3ac6bcb9e357dcf17f7fd01961efa9572bdbee41c48b746bbafc9049e0dde1a5fa98d655fb235c425fd235]) (by decide+kernel)
def stopd6_91:=stops 32 [0x25e69d2fe104852a0105023cd242855481f27bf7c04be132c7896e005103f0f08b47e112a01b8d1f1b9bba1b9a1baa1b8a0a4208190714a4883f14d000c68fc5e520284d3379487e0045cd0c4e33148195f0039abf]
set_option maxHeartbeats 0 in
theorem stopl6_91:stopL6 stopd6_91:=stopg6 (stoph 133 1711 [0xc0195764ebe7393d58d755db2363c3605ceac9f77484a3738d7373effddf2362435fd7848d8d0d8b1ce4f56362435b578c8635f5ceac9f7948d6b0d870d855e737acebf7bc8d7f1deeb1aeebe246be8f7758d830d810d7f0d7d02c57b406f9935f1ac61af21af6e781b95f5235e4ce7fa358caf7dcdff39c9eaf9e35ed5bff1c,0x1c6c9adf91b260f704db43dc52ae199ea76e1874ee491b1a29ae8d915cb2362c12e8ebb9e46c886c4ae89e737dd77548d8714e76eb91b0a1d6360]) (by decide+kernel)
def stopd6_92:=stops 32 [0x19400731e9060e48d77927d14c0cd7403354831bac4095496303c9f4830735d00218d4530335d1099bad65f5f7562fafba617d7dd64bebeea04b097103153f04aa3ebc3440fcf]
set_option maxHeartbeats 0 in
theorem stopl6_92:stopL6 stopd6_92:=stopg6 (stoph 94 1700 [0xda30d9f2b06cc84aacd8d971b1572c1b428c6ce86cfa31b421b3e39e12cff6704d8d95032c4d8c626c1b6366c6c6ce86cc836366c36646be7fc04aa8f06cb81b2a0658c6ffc3de58c3efe0ec007ea5809d002952f3e6ed8d915a535]) (by decide+kernel)
def stopd6_93:=stops 32 [0x105b0afcb6896b1fd7a4822f800ab53e38d7d17c00558c3e2f2d23f855ac57e59c7f0abb897de26e18d5de5943f881cc3031a95cc2c720522da179c722f8a60618c105081cc7d7309f84d51dc51066dc0cf452830e66d1460012a40fbd]
set_option maxHeartbeats 0 in
theorem stopl6_93:stopL6 stopd6_93:=stopg6 (stoph 49 1741 [0xcd888624b67e59c638ee5161fffb41236a436a451b4e2851b4e28ef18c39ffc1b4a06c6578369436846c55d559b]) (by decide+kernel)
def stopd6_94:=stops 32 [0x6e8c43711968bb622e9a6f68b92f96ea1f906800e687e2ef6e1ba27e004053b44e33208395f448ebf002085cf8df21bed3820422ea770dd2887e01a31f971588be1c6c00d18fcb78df302953c63da2db40bd697cb748906ea3f308804155f5eb7f]
set_option maxHeartbeats 0 in
theorem stopl6_94:stopL6 stopd6_94:=stopg6 (stoph 80 1749 [0x19b9e92da69670ff9b06b512093c1bbbb71a982dd6ebab5122dd6eb379835c7408ae69e4ff9b3ffaf51a79361b057e0eda9ab971a4b068b75cdd4758b01f4855ea03ec762b80a504f967bcb]) (by decide+kernel)
def stopd6_95:=stops 32 [0x27fe13bcbaa7e5b68806f91ba84fcf0d9b91b9003c347e508dd1dc01666e804fd2f91ba1e0a7711b13f66f2e69dc009fa83e371a7c08fda404de290316ea1f8078cdc22d1f80dcd0f8dc521040c83837505ba81ba911f8e45f42f8a680066831397]
set_option maxHeartbeats 0 in
theorem stopl6_95:stopL6 stopd6_95:=stopg6 (stoph 79 1743 [0x56ce3ac2abb380a537e18dc10ab771e0dbf37e18dc10ab1b8206dfb596f15c3aa76f56aede36f43af476bac6dd8758db933320dbd7bcb1b66d73636dc67ecbf71b6206ddb5cdb3527fd9b91b72aebd3d1b6a1b6ed1daeb]) (by decide+kernel)
def stopd6_96:=stops 32 [0x26147f504be9dc0208d9e3a3f2070834144249306930292fe92fa92f692f24029ee221e5bd00c5a5f48518bbcbb8ff092221e2137709bcf157c50782bde9dcc09ba5f3c52c9dd009ba2fac6183416aeada8bda51027e11ef7]
set_option maxHeartbeats 0 in
theorem stopl6_96:stopL6 stopd6_96:=stopg6 (stoph 24 1761 [0x98b8ba61abafb1700f01b58c26803b4506d4]) (by decide+kernel)
def stopd6_97:=stops 32 [0x27a511fb492fb31e52e87a1073861f5798d0fe1067881f4f98b0bee1fc38d80020d4f986fafa8fe013f58860d155f5f30fe0199900419f0f804fca2ef993f6488097d5f989130e3f802fcd0ca2020db2141a1a770836cef]
set_option maxHeartbeats 0 in
theorem stopl6_97:stopL6 stopd6_97:=stopg6 (stoph 41 1760 [0x3ec1b920f8212c06301963ae13e5955c70559078221e26465443c]) (by decide+kernel)
def stopd6_98:=stops 32 [0x1f3fe1bef9e802dd2fccb9fa40e89058a848e490013f287b903c641299547d3476ce43ff1b69a3a10397724a3e1f33d26c8ee29ae8018cd6221e4fa39ae8010cd6b2fab10c23244021eaecc98991029714fd]
set_option maxHeartbeats 0 in
theorem stopl6_98:stopL6 stopd6_98:=stopg6 (stoph 74 1765 [0xacb96d3480ed7ba9b96d34803b52c1593f5fbc79981eb3b03eb068510967feb106580cbaeb0759ee3c19631810f1efbf2580fd7b014a282e08ba6af]) (by decide+kernel)
def stopd6_99:=stops 32 [0x7c3001016e7c6ee13b881c2927caee06053bdaf8b7ccd8fff0ab05ba6f2c542474fd18d0b5d2664a27744800a3d1ffc4bf49130f8c0946ae51eb11f15f149474302516b9828f45f3496ce43ff1b69a4a770b72c32c7cda8c2513bfc26416edf]
set_option maxHeartbeats 0 in
theorem stopl6_99:stopL6 stopd6_99:=stopg6 (stoph 45 1770 [0x28852c72a569e40689455a029eba823181b9eda79ffe226d1688d26d409d80276]) (by decide+kernel)
def stopd6_100:=stops 32 [0x23e85ba5f2c35fb47d20621ff8c05b961a76861df0f93e9404be2907162a1f90ffc48005b9619f1ebc4dc3029dd7e48520e3bcb5e69d7d9a5134626847f24747c5000b75371431abc21494ee791c7c5be67c7f0b73cb7cce8ff49725f1048eb7]
set_option maxHeartbeats 0 in
theorem stopl6_100:stopL6 stopd6_100:=stopg6 (stoph 54 1349 [0x1bc409d86ee80fa801e61bb61b260dd8d93261c9eae5a078519f5d4d88b0cff0ca1fe51bb2040440127831bb24c6e58586ba9ff]) (by decide+kernel)
def stopd6_101:=stops 32 [0x219bda4ac14a9bc026e98bb8022166e48a14a97c8857f51dc0052b3748b3c947700cbd61463a3051a7ac43014a97c884b277648812f8065e442c3c93120a5287ccef1370f729b3081c5327cae91268e9dfe19fa5f3494874ee912443e90efd]
set_option maxHeartbeats 0 in
theorem stopl6_101:stopL6 stopd6_101:=stopg6 (stoph 57 1775 [0xa8bd66be2e200d54015c0803550057036bdf82d0688dfd447df7e9810f01bf7e036a00fd003b44f0772836a6f0de501fa06b2]) (by decide+kernel)
def stopd6_102:=stops 32 [0x1f74c2fafba812c27e1514125ff4fb011704ea5f009fac43069697c01e5a3f6c13a9dcf2f423d8018cde2083adf35626a43f8010cdeb26f005197a04be00932f64861620e8be1872a7800a5187cdd5cc7f849102956f5717f]
set_option maxHeartbeats 0 in
theorem stopl6_102:stopL6 stopd6_102:=stopg6 (stoph 45 1779 [0xa5061e0fdf82b2580a56b86ee08865e7875fc0587af87014a2780fd00a506539e0da877e2f50142]) (by decide+kernel)
def stopd6_103:=stops 32 [0xcb5869ac44c00cbd628a39e6025d2f941964ee812f996b0d3588980197941b0b1db38bbb6b8cdb4a2892856732d60009767a79a858e9f4a1825c93db6cd78f72452318f9d51966b51f430c6bb110f17d102a240fdd]
set_option maxHeartbeats 0 in
theorem stopl6_103:stopL6 stopd6_103:=stopg6 (stoph 43 1781 [0x16a5672d4a51d80d6757a803b452b3d40688a9bca02940ccc6fd69a618a69800ed0a619b]) (by decide+kernel)
def stopd6_104:=stops 32 [0x4a6d53ea24009fcd99149c64fba1b209233a7788879378028c2260055e4a336d4057c033d24212bb4f3d80d3ecd8a1c884ba3812ec028d13fa7f092221e2097709bca0c627734d4fca0cf353b9a6a7e91a58ef7]
set_option maxHeartbeats 0 in
theorem stopl6_104:stopL6 stopd6_104:=stopg6 (stoph 59 1786 [0x7b8b88781c2803b5ae59bca03b49d4059f58182d36ab19ca03454f01a2a78546b36badaa9e7d6cdf796e140668a6f568d16d44b5]) (by decide+kernel)
def stopd6_105:=stops 32 [0x8c937abeb62ee237f891f379bb0bea039da7885a7e58afb7f885964102a0d5b64ee2969ffe4914be18a9f923d1f434254f0e360b3b1130031f16fd0b74c2fba5f4480126e526dd3f58860df1cf2c9dd02f9a5f2439ef7]
set_option maxHeartbeats 0 in
theorem stopl6_105:stopL6 stopd6_105:=stopg6 (stoph 43 1790 [0x31871b700e01c4deb6e6e3ec1f626f181400a48156eea0eca0bb]) (by decide+kernel)
def stopd6_106:=stops 32 [0x396f448013748821770f96c8d05695f44c00d99b87ca0569245f14cda009283eb58cd93e88597ef090a5b63e3710b2fdd08d926c7c6f18fd0c56c9dc864525ffdd17d73f37c8643f80fc38f8fcdf8ff70af80fc48fb7]
set_option maxHeartbeats 0 in
theorem stopl6_106:stopL6 stopd6_106:=stopg6 (stoph 72 1362 [0x5b8e1b0e153b2a2bf481eb0e190e1708e130e1b0e193b8aad08e172b96a6ebf48e150e137b1556296e383c384498e0d0e110e0b7b1c1eb71c1e1c1a1c168c038e090e0701e3c0e3814380c071c020f1bb81e3a8ee5771]) (by decide+kernel)
def stopd6_107:=stops 32 [0x7cb02b49281f2c0ad6cc07cb02b49283e5713326c5be838f225382829d41775ddb466c912503427ceaf9e1f2b7856a9ec128c0e8c0a9713787cb02b4934f1776c8df7142a336409281a13eda62e1fcf2b388243942723b614ef]
set_option maxHeartbeats 0 in
theorem stopl6_107:stopL6 stopd6_107:=stopg6 (stoph 53 1806 [0xaec0d05661690e92e91e93e82bb14e82b33b03d603bb03d60e07039343d7377cea447de77257777779517706fb168134ae651dc]) (by decide+kernel)
def stopd6_108:=stops 32 [0x2164ffa2bd01b941f1b8a41c443738e8fcaec722f9e2b7002141f4b8e30d4be62e938a9dc3dd4a0365b988591225540a40cbbbeb87ca4e1aeefae15a8c128c0e89ea89e68c0a81469612a25c6cf7]
set_option maxHeartbeats 0 in
theorem stopl6_108:stopL6 stopd6_108:=stopg6 (stoph 66 1813 [0x1dcd77164aebb8b26bbbb8d2eee3c83bb912e4ce375a1c0f59d81dca90576d225da0acced0566ae79b8d20acda2483a113415d80f59de607a82bb3b03d67607ad980703e61c0f59de607]) (by decide+kernel)
def stopd6_109:=stops 32 [0xb897a0090c3f351b941d14fb70b336b262024d7526d12651835125d3ed865c49562c2924ee463e5d0a34b09512e27d00cf4a2f5245976bc243422667cf2f0b27710be89f773dd82c7f10b448145f95ece4a1e8078a0fb7]
set_option maxHeartbeats 0 in
theorem stopl6_109:stopL6 stopd6_109:=stopg6 (stoph 40 1827 [0x10f17f8e5bf717f2dfba7eeaeb6edb3fdcb6504a38936ece208edbfabb94]) (by decide+kernel)
def stopd6_110:=stops 32 [0x735d00218d4530335d1099baf25f5fb4f2fa1ee9e6c32e0a6bb113e920996750a365420d743a52b27db0a0d719749786750a36541cd7488d3e8a60e2cdb5f7592fafba813ed865c44a008d60fbd]
set_option maxHeartbeats 0 in
theorem stopl6_110:stopL6 stopd6_110:=stopg6 (stoph 59 1829 [0xa6d45a0e620ebe0fbaa654a03ec262fead7689b8b55a200a91497ee6ecda9b936a9e69d734c16803f55068029454]) (by decide+kernel)
def stopd6_111:=stops 32 [0x584b89429f584c4cd3dd84b893ebece989d11fec25c49d5f673c4e68fe92e2ee93963db08d84307dc4beaf63f451066dc0cf452830e66d14c20c0ca00398f483072460530335d00cd520c6eae0b6888c40fdd]
set_option maxHeartbeats 0 in
theorem stopl6_111:stopL6 stopd6_111:=stopg6 (stoph 48 1841 [0x2b00f07de202241c736b5abc736aa09ec9a239ad5d64d0368e691bd47339307348733841e7810301b4014215b5]) (by decide+kernel)
def stopd6_112:=stops 32 [0x116145dc29b9038008243938bceb86437c9704ee29030e8a2a5a45f586304839cf8ae00a583e371d14b057c92c187cae37297c01262f70af8056e61324499143e570e92be78e7a02450fab8748fe1469706fa01cb3c94eaa3f49bb08499b8df]
set_option maxHeartbeats 0 in
theorem stopl6_112:stopL6 stopd6_112:=stopg6 (stoph 52 1829 [0x8e7b2851284c90e637b1ce61ce22eb1cc20f622397dec72e87d87b770630737a382cefc03c07aa042a03b5596cf]) (by decide+kernel)
def stopd6_113:=stops 32 [0x5191118df156180a320c7c3a51f86b888f87c90aba1fd41c88f80ab0a7c0074a022c921f80a838f87c3a5222f92e438f89f51414d000c486270b8a40cafceda7d00486e4f8dc28d2a25f004a11f379d90b0970af923c40f93c4074a2a0df1c7967925cdf]
set_option maxHeartbeats 0 in
theorem stopl6_113:stopL6 stopd6_113:=stopg6 (stoph 61 1842 [0x73f873a873f873a873d873e873e857fb1cf6128e79039cc57d8e7908ef1cf6239dc3aea0e7157d83bfb017728e770e77007829839d4335dc739873aa9a39c4ef5]) (by decide+kernel)
def stopd6_114:=stops 32 [0x28d2a074a2f86ed70f8fb819090d9a03074a2fce20d5e774bbe067625e0f8deb27d0d71974978c47cea2ac22f964b0e4ccfd41c78fa7b95083952fd475e725f0f7606c9dba838514faeb7f872abefdf00afce3121cf0fd7]
set_option maxHeartbeats 0 in
theorem stopl6_114:stopL6 stopd6_114:=stopg6 (stoph 55 1855 [0x1528b41bcdd6f54a7b748754c5a87a1284506fbafba82b90351a0e242d071256c371bad7a2415cb6d9cc1a2d4682b93b6a8d1ae79e60ae463a9cb530e35]) (by decide+kernel)
def stopd6_115:=stops 32 [0x4f0afa7a2af9e9d84fb38f2773932ec3dcf27b2c94edfacf2f739732c92fc3643dd3dbf69e3f45143dd7972e37cf447f0f740d93eee0a2a7d1441cb612f929df4eef7d1561aec44fa48267a1f3abc41b34be49e103e570e914df]
set_option maxHeartbeats 0 in
theorem stopl6_115:stopL6 stopd6_115:=stopg6 (stoph 59 1869 [0x3ec09a806592d8e1bc794d04de9a6e146de34dc0e68373592c6dc735a09b9ad294054bdfbc7022480682b9541be825281b5]) (by decide+kernel)
def stopd6_116:=stops 32 [0xa50668e60530719fcc80a1f1b9e2be819143e576c5df33376435250f95c3c5b2770cd3d547efbac8a951f4a2d70f118f6b654aae9ea9be80a951f5e166ea1d2beb64ea29598731e851b052990e60f3052900e6ba7aa23a8119b0fd]
set_option maxHeartbeats 0 in
theorem stopl6_116:stopL6 stopd6_116:=stopg6 (stoph 38 1871 [0x25678e7378a5e3910c09d80e07007ea5809d00a5002952f3e6c5c26807cc01a04ed50276030e01da049a]) (by decide+kernel)
def stopd6_117:=stops 32 [0x6c83a0a3eba5023ff45f672af895ddc97c5307226052800e63ee12f8010a2e39a78056e812143eae24a3fac418557d8547ea00d165d1256056942c7c3a6c5195c3354798f9452f9863d87de357e8596ea06cf7]
set_option maxHeartbeats 0 in
theorem stopl6_117:stopL6 stopd6_117:=stopg6 (stoph 65 1876 [0x4ac2d00529e1978a4df70912802944d0256792732d5e2906bc7222ea183513c73b6c8883b812b0b409d95a4d069b41599e491dba415d8159aa0accf24812b3cb2adabcb3b6ce7b64934b50256268603b55]) (by decide+kernel)
def stopd6_118:=stops 32 [0xf1abf42cd743a55f6c9dc51833590e3e1fe81b69f5d0689e6ba1ee81b2ad8a2a5d44c0067cf34f0080a1f177101092a0569440fbabec2aaea51abef9e332afcf1a5d0031ec7c5855f0d13f5011408a42078df]
set_option maxHeartbeats 0 in
theorem stopl6_118:stopL6 stopd6_118:=stopg6 (stoph 83 1885 [0xd0c9f5301f60c076809d937726a03ec6f007685302560680294061d2ddc937ec0528a00a53bb204aceeef4a36a20dacef48edd204f40dabd1169792804bbf2efb7cd5dc6beddd9d5f3f4a00ed6dd32c0528014aacb96ef480ed7b014afbddba4a00ed6df3577]) (by decide+kernel)
def stopd6_119:=stops 32 [0xb0a38dc60b2cb8028cdd62186c8bef0b3370e92fc335b20f19bf42ccf43a50fd63860a163e976d99b143e376463a9743e4a2343f2510c328c2eafcf2a62575c25f105135d91e9b2e87cb07e4a163e1d3628aae19ac828cf9f]
set_option maxHeartbeats 0 in
theorem stopl6_119:stopL6 stopd6_119:=stopg6 (stoph 90 1890 [0x6da0d01d19de9f7bacbbc1d0a77e38d16e341a2d775772945dd7d94a2ed8e5be614e8eb37857a3ac8749a47a6d7727729cfdb99401fa146e5d99f7b7c979f401fa02769603f45007e9db9280fb0603b404ec982bb035dc91dc2415d8159815db301f6]) (by decide+kernel)
def stopd6_120:=stops 32 [0x2728735744a78cdfa33ddcc7096e0040e3f0281c6e2eb146039cb1f00f960569463ebac5ddf5cc2073a0579770f96056b1630c36657581ce58f807cb02b4a31f3d62de614f0e76c8def0b35712558df]
set_option maxHeartbeats 0 in
theorem stopl6_120:stopL6 stopd6_120:=stopg6 (stoph 89 1891 [0xe74a6ba589d29a3aedcb68eb17663475bad3ad1dd77422fb58ed903a30746f3630e0aec0acc3b64ec230e0aec0acc07acec0eec0f58381c769abad2bd05761da2a934af41599dd415dada1e377982b3078fde0bb85771f657717785]) (by decide+kernel)
def stopd6_121:=stops 32 [0x57a54b5b34f575874df5869ebecf587f0e360b3b1130031f25d5b615e2dec34f57586cdf3069ebecf49fdc58df3d93fb861be7ae7f9e71ecc253a1295625f78462ebbabe97d09963c2cbd7a1e47d7841abc02cdf]
set_option maxHeartbeats 0 in
theorem stopl6_121:stopL6 stopd6_121:=stopg6 (stoph 78 1855 [0xc6043c06e0edd1bdbfb0f606e0223b6c1fbf04de9c71de31810f03b0771c18fbf0760ef230560ec28eab6beb1d5235eb007682d5d861d30572]) (by decide+kernel)
def stopd6_122:=stops 32 [0x2830fc5c7452f871b059d631f1457d13001853ef0c3bab05bd7d70c37cf6c7f30b12fa1f9443f00c7ccbc39dadb10ac45f0e360053e1ce33ab6cc30fa0f5d620f648c256a12acdf7dd58bebee9835147d44c00b02bcf9f]
set_option maxHeartbeats 0 in
theorem stopl6_122:stopL6 stopd6_122:=stopg6 (stoph 81 1903 [0x2836a6b1765abbb704a2d614a894d6087021e29edd3f6460ec014a8068b4a96e0abd418f05d8460ec18c08780a58c3f7e0ecd61ac]) (by decide+kernel)
def stopd6_123:=stops 32 [0x312a311aba1028dc38d82ce298fbc14eef45f423d57c49747071a9f30df4af0fe894298394f8018c5e22bef9e792f8010c5eb1be6189d3e92e871a1f8b78a65d08162e35ec7d895a6b11b5d08128adcc085a5f1af28bf]
set_option maxHeartbeats 0 in
theorem stopl6_123:stopL6 stopd6_123:=stopg6 (stoph 142 1905 [0x69bd83bddbfc7ec3800ad14e0ef503bb43b1de61de2e7d3bf1dde7667dedf226e3bb56e6e14a09451f7e46537828d0b08c3fbefc031f60c74183ec403076e7dee520f9c0eeb77e23bad1c7045dc137771dd2370a31851dd20a77f1cf603ec4df2c3701378e3b06853bf4680b5df43d8c6ffddd41f6351]) (by decide+kernel)
def stopd6_124:=stops 32 [0x5061f8b8dca1edac4be36e8fbcb840a3ec568c5296e1071b06bc800c29f853917c05462e1ee81b2ad8a2a5d0e360b3b113000ceb1f6275767c54f9ef57492d579ed4ba1c6c004baa3e1c6c16762260033a605bc674fdd]
set_option maxHeartbeats 0 in
theorem stopl6_124:stopL6 stopd6_124:=stopg6 (stoph 137 1916 [0xc601e7b055b5139a52e74f511a2c3bf4325dd51aeec828b6ef341e7b3df7e2c3fff3729c18e8017aac8ea6d357727deed30fa507aa04017a29a30fa0d3bf8e7b3d8fff2a7befcf7df826f5b7371f60fb0a5016683f7e7beffdf7f1c373df7e1bc73dc70dc10a9efbff7df8281e7b0137]) (by decide+kernel)
def stopd6_125:=stops 32 [0x2b1caa3a12aa3e84086287c6f813b17e217893ec05bc55d022d1ff21cc4f14e0618e2f114007458dc83071e69eb92f9e53720b001038fc5f22bfc0a277796917ccbd131f9f34ba1bb31f75896e8644c7e221e2584aadf]
set_option maxHeartbeats 0 in
theorem stopl6_125:stopL6 stopd6_125:=stopg6 (stoph 76 1926 [0x32cb71d97d83440ebecf64d1a7f658e20df6ee4fa57aeeee0d129d07d96a5f6ee06efaea0c6043c16fac43810f05b74c35d44e38ee298ec]) (by decide+kernel)
def stopd6_126:=stops 32 [0x82ef4be7937e06000cc7e72bef9fcad2640be196198fe4b4af9b38fe791c1df5a7ed3ea41b19a7b9f92ad3ee9f58c58bd1ed1300112b3d9f53f6b6445f0c999745fd819758894f8f4b8508ff225f17f4fed11ee95662d46f0c98e54fdd]
set_option maxHeartbeats 0 in
theorem stopl6_126:stopL6 stopd6_126:=stopg6 (stoph 42 1930 [0xefacd67b1f7bf49537924a51b29eff229898c7803740cb06d7ded8353aa69834deacb5]) (by decide+kernel)
def stopd6_127:=stops 32 [0x520627c28489d1e80c883e2130689f3a9b3a177a4fea31aa1e4708173c11dc4261dd3e750a7e09dc4952fa60d13c7cba6ce85de8c6a8791c2053f04be202851c1123717f40cbc887de0873cf15f716967882125b4df]
set_option maxHeartbeats 0 in
theorem stopl6_127:stopL6 stopd6_127:=stopg6 (stoph 88 1449 [0x3cb42da5ad9892825030078879585b3bdb33208f2f338f2d0f2b00f1d470794aff8575b33220f230f270f2554791aaccc8f2103c84cd4d478f9dc78d81e3e8f0a088f1d55999a8b332051aa6ccc88ebaa6ccc8b3523c6cee2ef517777]) (by decide+kernel)
def stopd6_128:=stops 32 [0x28143f9e20d3d725f0cf63853720e0e58008187e2efd63b614e94063d9e4de39a780106327c6e791c26f1cd3c0081613e3742b442947e80527fd5fc09d91f0d5c88be187a537536053e1e6afe237722243e72e4142c6ebf]
set_option maxHeartbeats 0 in
theorem stopl6_128:stopL6 stopd6_128:=stopg6 (stoph 83 1943 [0xdd241a4ddd647bf0ff80a16ed3bbcd41a4ddde4f61b9ec06d4dde4de26a0dde24ff94b58e6f12f04ebde640a57867def5252d5378675ef522f14fbdee441a9d53df2403faf7be48bc53ef7d928d4015a0e3c015a]) (by decide+kernel)
def stopd6_129:=stops 32 [0x1e4709bc0081f73e373c5f4830735d003baad442bfa7d5c4068108868bee0cdc7101acb8010add2c42e51ec0084a33e371db3cb7d058fee06656fa090fe332c1db1cb3c4220a08a5722fbe9c6659bbe9c76cadc0114881c9c2e793e8e6ba0041399f35a077f]
set_option maxHeartbeats 0 in
theorem stopl6_129:stopL6 stopd6_129:=stopg6 (stoph 105 1950 [0xf79bf4db9bfc8ebe52c738090076863169ba8b437983639506945a6652c70a31c28c601e0349a2d36a34a1824f666d2de534680780d07d837d8944045a09ec3fe0b40fdc78070d9e7ac5a032ea0d0a9ec43c]) (by decide+kernel)
def stopd6_130:=stops 32 [0x373863720c1c794e80085c7c1f0d118d7570df763cb0010e06270bbc10e79e4be21c423e9ed2e2be014bc20fd5ba21722f9e5007030f8dcf26f006dc442487cae791c26f002221f1bae45f20b0010382e5385cf26f00212ccfb7]
set_option maxHeartbeats 0 in
theorem stopl6_130:stopL6 stopd6_130:=stopg6 (stoph 128 1961 [0x1ef90ddfe75ddf090a30e90120b74afd2eef8ceff35d651686d06935f1977aa6824aa722f8cbe526fd22ea035d235dea51268577146959a6fb25abb8b49aeef848bb9b408eaae9df66a99b5d6977cfaf6a35e7d0c0d83453d922dde66ae8cd4a2deb9113fc283d9250a09403c128577b9aa7bdcd758f596f735d71c]) (by decide+kernel)
def stopd6_131:=stops 32 [0x20c1c794f0430733e89720fd01e69776101a2d6a7833d8dc3dd81b2acc40a2b1ad461e2b7702b2d177e1cf38bbf0ee1c10368007d903f1708b26f894d4f3819ee54684381c7e3c10b945de2b7001a278fbd]
set_option maxHeartbeats 0 in
theorem stopl6_131:stopL6 stopd6_131:=stopg6 (stoph 175 1889 [0x8f937b64247cab5bb8f8b03e4c7bc8241f0847c9bdb232ed2e433ac7c8b22928f8f3253af23905eb1075f07b58ac9c83e35ac7bc803861f161eee1f121f0ed63e143dd42ca490f25349cb27ecb2b392c83d7c3dac3ddcee3e0c3e043dfc3df43dedac7b587bc87bb87ba87ac87a787a0879d9969c9a407b9b5bb8234758f6d54,0xc54a4eb172c6498ec863e84ef1ca3b958d976947cf83fc7ca87c6841d7c1eda1f3207c687cf8477487ce807c48f627fc1f3611f0e18e7bd7c0a3e1420ebe3b1f3a1f36f63e4ceec7cbb5dd8e9768f6114c7e47c987ccbd83530f970]) (by decide+kernel)
def stopd6_132:=stops 32 [0x6c9db1038514f975e22c1a1bda2c0a1bcabe306ae867a5447057c42973040e1833e5ddc4b86d517d2dcc20725a9f2b8c9ae45f1088acba788327847a84063aab861c78f93e015f9c75c40ec47cba41032be306b91f4344f33d25744bf]
set_option maxHeartbeats 0 in
theorem stopl6_132:stopL6 stopd6_132:=stopg6 (stoph 90 2001 [0x2665da6ba4e4c34df4a73a9f2b277bc9cd533bd0c1279bf734ea6fbc84824f06fbaef54e1a6fbad075ddfc9af1f299be82b906093c73aadcd3a9aebf526fbac08eb5943e3a5dddcbac1bc7cd75bb941c481a1c62d2d45bac37ea5dc15c8049e0ea9d63d6204ac5]) (by decide+kernel)
def stopd6_133:=stops 32 [0x1b69f44200d13e5d3c9a31b5bc364eb7028ab698d8fe1ee4e03650f61a241b344072b27868905ba7883952f880d165d707993c4128aae868906da1ca791bc474207c5d0c1a278f9b5c257a6ff07bbf69e5f5c6246d3cc101a29ba38f0679f278728df10383dcfdb]
set_option maxHeartbeats 0 in
theorem stopl6_133:stopL6 stopd6_133:=stopg6 (stoph 66 1988 [0x6f280ed263e7c09bfb001420014207ce8dc441f363707cc87cb813c87de9e491f7a057279647ca807687c987c88d88603b5ef1e698e0fa7026e0fa714a02a400a1008a403b5edabbd4a3ebd5]) (by decide+kernel)
def stopd6_134:=stops 32 [0x25363714d3c013ab1b8a6066ba015a8efa4187cea1a64a687e1845d67c2225342753be20efa3e8c18a187c3c14eeae425747d14d000c30fc5781ea29a4a683d33c9f58e4ac53dab0abf42e942a793e9829c1a7ba1357e84577a0f4a0d3cfd]
set_option maxHeartbeats 0 in
theorem stopl6_134:stopL6 stopd6_134:=stopg6 (stoph 102 2015 [0xcf9e0d8e5b50ca1fe2d08d6a8b44243b339e12cff670a8ce6f966b023a01bae04977dca408eb5811d3beb358bd523b9c8b0aeb771d63d526e720f15ec5eb9dd24de003b47b835f89014a0d8bf888b8cb17aafe029400a50a667c5fc73fee5f]) (by decide+kernel)
def stopd6_135:=stops 32 [0xc769028f641819b6a260011967b432beae45fa8e0a6977e1c006187d2f13823b866ba019aa46ea28d7433a68018e6a1a6c0b311953d0cd3c044847c6eb917c5340030c3f17e09dc04217d3e375c8be29a001861f4b88bf0477144a630fcf]
set_option maxHeartbeats 0 in
theorem stopl6_135:stopL6 stopd6_135:=stopg6 (stoph 81 2023 [0x67ef6c1a99b5dfd9efa5aceb468d411bef8090772568860df6fbcfaeab445a0d4c36d441e781030545a6f516d4a834af9af4e8353dee75ef935d7be4f7fbecf7e6c1b8d4d1a2d36eb56d75ab459b5]) (by decide+kernel)
def stopd6_136:=stops 32 [0x19400531f7cfe483f297c336d00af43f5235da2147d7e1c33829a006061f8bf01770d09d34c1ae800fd187e350cc14c3067c2ce107e9f1e87ba06caf628abe940adf3977c49f430e59f1287d3eb1fb1ea7ba1d289436fd]
set_option maxHeartbeats 0 in
theorem stopl6_136:stopL6 stopd6_136:=stopg6 (stoph 76 2034 [0x1dcbe912951dc9bef87977f6ff4fb36e649ee7bfc62ee037df0920fb54d177f6fdceb7fe4b99a6eb7fa462f40fd8b4b99ffd80241aef04c8b53764bd357f66b17b044bb86e12cb60b41975]) (by decide+kernel)
def stopd6_137:=stops 32 [0xdd19767357c429aec015fe83167510a51f00b9808b60355c0f3597001b11f8a845a3701898d4e5d8c6ecdc53032970a122763500f061f0ba42ef42ff41430fc75e0a67d7212b97e1a7c11b859ae43e4323be16053e188650f0af868428fcf]
set_option maxHeartbeats 0 in
theorem stopl6_137:stopL6 stopd6_137:=stopg6 (stoph 146 2041 [0x74c15c8a0d0eaee3014f17222ea56e95e9ce9dea5ebbeb28758067df15235d6105daf8b92eb102fef7c5c83090c79580275f1723aca2179e040c22da8059419480e40a285b0049c5c8b0d6ee0936019f7c648512b9855ff96737f4d641e23417728b40e009e266aee1d5dc33795ff91e224a23bc013c4cd7589341b5761ddea5,0x6b0ad7bacddb747618]) (by decide+kernel)
def stopd6_138:=stops 32 [0x1e69fe227a1822c71f0f034062724f8ec4d3a1822545d914c0373219f0dd2e5ab928a4207cba20681f79117cadc731f1b34be39129fe54469f5904c0d0ff90e31d3e2ea23b5736d18a0c18a6ba4c2825eaff420c1b3a2e65d08152e187a5977029f0f39c30fd7]
set_option maxHeartbeats 0 in
theorem stopl6_138:stopL6 stopd6_138:=stopg6 (stoph 95 2056 [0x6be32403a2f7c64941a2ee089d7c6cd758346a20303cebe324a209bc3ac1bc6cfbaf1b20d0ea9834d09137cb35952b2eeba8375bbebe3643049e63d4ea8d0c4f8c9023a56f348753f68604749d380a755ce019f7c5c82e3002f43b14695082e082e]) (by decide+kernel)
def stopd6_139:=stops 32 [0x64e025fdcc969de8b4521f84cf463d7841245014f8a2fc55f123d7af781a0248a7281870ab9f0fa280815717e39128fb24b191cdbbe5de32031f4b956e0094481f1e840a515a514a513a512a7ef03165abd08b0d543f00187a4fbd]
set_option maxHeartbeats 0 in
theorem stopl6_139:stopL6 stopd6_139:=stopg6 (stoph 87 2052 [0x9872df2ca1bbdbbb7da55fefdd3f5ef325776e52dc81e9d8903d6b7e25f997728eb207613d96765fa9d7bdc8640e4eeeef7a0b5c40dc40d5ac819959ee12b440c5ac817b584397b205af7d7bec8092c34e4d7ddf7d640ac055c40a5bec824b57590276b0813ab2c]) (by decide+kernel)
def stopd6_140:=stops 32 [0x1e10356022f8ec0c7e0171a1124831aaa0696022f925a83124a6b8ec0a7c3ce0217c30ec07e3af034052732a625030e31f3e5dec9fe2809f672af00afce0896ae3f2392fbc0894afbbc2771c7be88097c74e5afb823d3bc01b54bfb92dd096a112f7]
set_option maxHeartbeats 0 in
theorem stopl6_140:stopL6 stopd6_140:=stopg6 (stoph 60 1168 [0x1d943a64124ec30e9904914a1bb1b26208e208a4c390471045261c821adc811881f8390435ba623e9c410440fdac613931846f6249423b0c3a79a48c21540ddc12881c]) (by decide+kernel)
def stopd6_141:=stops 32 [0x30e1e93e6d0f33be00b106ab368dbb020430e3e1fa3143df43e14a2f465746554653465157de06c0c781bb403e1f3e12bec9ec64d6606761ca7e71400db40628145fc0aa9d871f0f860e5454808be1ee60c38364fdb]
set_option maxHeartbeats 0 in
theorem stopl6_141:stopL6 stopd6_141:=stopg6 (stoph 78 1858 [0x83093ab67dd5b29905b1057105910550bb2bb0c3a61d30ddf9e905f105d261d309d75749482db590433b20b2776e1bbb70572120ae120aa120ae20aa10dd8bb0c3a60ae4520a6209a071220a220a620a21d1e05722082286ec8278825930e413c4134412d5]) (by decide+kernel)
def stopd6_142:=stops 32 [0xf0f7f1d17d42f1dfc06ca7308127fd835451f0bf01bd0c3d228f9b492cbb124a371b717e1e64301f1fa351fc9243cd73a331ed967c2771b74f43dd3c86a8a6da4968493893ae02f4c7c3553c9efa1f0a32ba32aa329a3289df005d872af0d580ef]
set_option maxHeartbeats 0 in
theorem stopl6_142:stopL6 stopd6_142:=stopg6 (stoph 63 2096 [0x3790d49bf2d23ec11085582572bc37026af79ec09ab5c79ec110bd94f3718e7b3dfba72fdc287beb07dfbf7aa62ae075f75f7cc4d53]) (by decide+kernel)
def stopd6_143:=stops 32 [0x1b3c08f6ae24a57fa0a6baf177e85f5e047b5712520808f8083e12bef082d70c780afd1d8eefde207012fb2d847a777ef0fb808be4a22881f6da393fd1b87b2f563e386c1c13761021883cf8f46dd02053708f9c95fb07ba0367023b1b74081f0b7]
set_option maxHeartbeats 0 in
theorem stopl6_143:stopL6 stopd6_143:=stopg6 (stoph 99 1182 [0x10810c413b8947107f3b907d3b907f107d06f101da2bb2bbbbc61c4a2839b907b0943261c83d8396320f21120ee20ea206e0836880b883995840d441dc106b10152b0819883a8834880988398838820de082ba39ee3841551cf62002f420c3f7b12821f604d44135ee9e1ec61b99d5c120da20d620d2186af75]) (by decide+kernel)
def stopd6_144:=stops 13 [0x33084ca197c9e25da3b84cb2eb3d4bbe89f44946fbce840f9742651e2130a097abfd2025d3df20df]
set_option maxHeartbeats 0 in
theorem stopl6_144:stopL6 stopd6_144:=stopg6 (stoph 29 1737 [0x1437840e4ee520fa20fe1d9438d30e1bbaa61edc3130e5]) (by decide+kernel)
def stop_d_6:=(((((((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++(stopd6_7++stopd6_8))))++(((stopd6_9++stopd6_10)++(stopd6_11++stopd6_12))++((stopd6_13++stopd6_14)++(stopd6_15++(stopd6_16++stopd6_17)))))++((((stopd6_18++stopd6_19)++(stopd6_20++stopd6_21))++((stopd6_22++stopd6_23)++(stopd6_24++(stopd6_25++stopd6_26))))++(((stopd6_27++stopd6_28)++(stopd6_29++stopd6_30))++((stopd6_31++stopd6_32)++(stopd6_33++(stopd6_34++stopd6_35))))))++(((((stopd6_36++stopd6_37)++(stopd6_38++stopd6_39))++((stopd6_40++stopd6_41)++(stopd6_42++(stopd6_43++stopd6_44))))++(((stopd6_45++stopd6_46)++(stopd6_47++stopd6_48))++((stopd6_49++stopd6_50)++(stopd6_51++(stopd6_52++stopd6_53)))))++((((stopd6_54++stopd6_55)++(stopd6_56++stopd6_57))++((stopd6_58++stopd6_59)++(stopd6_60++(stopd6_61++stopd6_62))))++(((stopd6_63++stopd6_64)++(stopd6_65++stopd6_66))++((stopd6_67++stopd6_68)++(stopd6_69++(stopd6_70++stopd6_71)))))))++((((((stopd6_72++stopd6_73)++(stopd6_74++stopd6_75))++((stopd6_76++stopd6_77)++(stopd6_78++(stopd6_79++stopd6_80))))++(((stopd6_81++stopd6_82)++(stopd6_83++stopd6_84))++((stopd6_85++stopd6_86)++(stopd6_87++(stopd6_88++stopd6_89)))))++((((stopd6_90++stopd6_91)++(stopd6_92++stopd6_93))++((stopd6_94++stopd6_95)++(stopd6_96++(stopd6_97++stopd6_98))))++(((stopd6_99++stopd6_100)++(stopd6_101++stopd6_102))++((stopd6_103++stopd6_104)++(stopd6_105++(stopd6_106++stopd6_107))))))++(((((stopd6_108++stopd6_109)++(stopd6_110++stopd6_111))++((stopd6_112++stopd6_113)++(stopd6_114++(stopd6_115++stopd6_116))))++(((stopd6_117++stopd6_118)++(stopd6_119++stopd6_120))++((stopd6_121++stopd6_122)++(stopd6_123++(stopd6_124++stopd6_125)))))++((((stopd6_126++stopd6_127)++(stopd6_128++stopd6_129))++((stopd6_130++stopd6_131)++(stopd6_132++(stopd6_133++stopd6_134))))++(((stopd6_135++stopd6_136)++(stopd6_137++(stopd6_138++stopd6_139)))++((stopd6_140++stopd6_141)++(stopd6_142++(stopd6_143++stopd6_144))))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 (LA stopl6_7 stopl6_8)))) (LA (LA (LA stopl6_9 stopl6_10) (LA stopl6_11 stopl6_12)) (LA (LA stopl6_13 stopl6_14) (LA stopl6_15 (LA stopl6_16 stopl6_17))))) (LA (LA (LA (LA stopl6_18 stopl6_19) (LA stopl6_20 stopl6_21)) (LA (LA stopl6_22 stopl6_23) (LA stopl6_24 (LA stopl6_25 stopl6_26)))) (LA (LA (LA stopl6_27 stopl6_28) (LA stopl6_29 stopl6_30)) (LA (LA stopl6_31 stopl6_32) (LA stopl6_33 (LA stopl6_34 stopl6_35)))))) (LA (LA (LA (LA (LA stopl6_36 stopl6_37) (LA stopl6_38 stopl6_39)) (LA (LA stopl6_40 stopl6_41) (LA stopl6_42 (LA stopl6_43 stopl6_44)))) (LA (LA (LA stopl6_45 stopl6_46) (LA stopl6_47 stopl6_48)) (LA (LA stopl6_49 stopl6_50) (LA stopl6_51 (LA stopl6_52 stopl6_53))))) (LA (LA (LA (LA stopl6_54 stopl6_55) (LA stopl6_56 stopl6_57)) (LA (LA stopl6_58 stopl6_59) (LA stopl6_60 (LA stopl6_61 stopl6_62)))) (LA (LA (LA stopl6_63 stopl6_64) (LA stopl6_65 stopl6_66)) (LA (LA stopl6_67 stopl6_68) (LA stopl6_69 (LA stopl6_70 stopl6_71))))))) (LA (LA (LA (LA (LA (LA stopl6_72 stopl6_73) (LA stopl6_74 stopl6_75)) (LA (LA stopl6_76 stopl6_77) (LA stopl6_78 (LA stopl6_79 stopl6_80)))) (LA (LA (LA stopl6_81 stopl6_82) (LA stopl6_83 stopl6_84)) (LA (LA stopl6_85 stopl6_86) (LA stopl6_87 (LA stopl6_88 stopl6_89))))) (LA (LA (LA (LA stopl6_90 stopl6_91) (LA stopl6_92 stopl6_93)) (LA (LA stopl6_94 stopl6_95) (LA stopl6_96 (LA stopl6_97 stopl6_98)))) (LA (LA (LA stopl6_99 stopl6_100) (LA stopl6_101 stopl6_102)) (LA (LA stopl6_103 stopl6_104) (LA stopl6_105 (LA stopl6_106 stopl6_107)))))) (LA (LA (LA (LA (LA stopl6_108 stopl6_109) (LA stopl6_110 stopl6_111)) (LA (LA stopl6_112 stopl6_113) (LA stopl6_114 (LA stopl6_115 stopl6_116)))) (LA (LA (LA stopl6_117 stopl6_118) (LA stopl6_119 stopl6_120)) (LA (LA stopl6_121 stopl6_122) (LA stopl6_123 (LA stopl6_124 stopl6_125))))) (LA (LA (LA (LA stopl6_126 stopl6_127) (LA stopl6_128 stopl6_129)) (LA (LA stopl6_130 stopl6_131) (LA stopl6_132 (LA stopl6_133 stopl6_134)))) (LA (LA (LA stopl6_135 stopl6_136) (LA stopl6_137 (LA stopl6_138 stopl6_139))) (LA (LA stopl6_140 stopl6_141) (LA stopl6_142 (LA stopl6_143 stopl6_144))))))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 615 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0x33d3809bcaa2fb48a3decf4e6d11350c8d163d1635290d0e65113d02984181983857594828f05747c5947e8f0574c8588a28f05748ad947a8d8905be8067a7013790c9215d54fd]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 406 618 [0x6d4382f15566a0bbe32ce735fa705f5cc0e4bc792e5e540f522f9d62043a63aef82f971e4b292d49cf4e553cc386f92f2ccc86971a53a73d4b9a6535c55f9a85567be32ca0d44cd70487265b3ca89d6dc9b4fae08cb84b79a1c8fdf7cd7971fa1535e71e08ae3c962bae6078e5b979abccb616a27132d5d732b1854114b92dcb,0x12c5701e5530b50a07a93c4d63998179e73b39ef03d45c26584f503e64b92fcc4ea41e4bf23ce0503d6580954f30e24b8958e386fc79ae3ce2553cc28bd4cba8a6511ac6f233f3040a0df9cece2750e7be4bcb56847a63a83b513065d443db0658fbc976a6d96cb0f77da1ea29db9612fc897581eb2ccc27d0b74df4f779fefd,0x4782084b15d878505673b38b69a072dd9681e2b24a936db423d8cbf4c7493a6582]) (by decide+kernel)
def stopd7_1:=stops 32 [0x17ea22ba2c8a0530337d00cf523040ddb2925291cbe9463fb490250ddaa40a420819072fa013d4883104226428859092285f4e4847914c20c0cc1c087bcffd]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 494 676 [0x59714f1856112c0f8595085930591058f058d058b0589058705851630b06d70b020afe0afa35c8c10abe093911f0967815ec15e434e503eec2bb82ba8d7119a6423f7c102b982b882b782b6842b595856905670565056308561055f46055d4d3241336e3fac2a99306585bb592156d5b66c0a4b57bdb31c0aa236db376faeb1c,0xaa0ba60b8e10ad215e92927c9185d113ac8173c1734172c05c905c7142d282b3897cf0f81715ef2858d05c346ef85a505c10bc2df805e16f416ec16e44616dc16d416cc16ac4d32215942c932f02d882d780b5a0b4a0b56193e43e16a5ef0b0a0b4e8c5e1694158c4b77c0a26322205a305a1059f059d461be4d32059b059908,0xaf60ae60ae21d89282ed5e17a417d450b0ad785f347c2f882f79d85db05d505b7051055e05ed14b7c9a66300f85eb0817a51f0bd20bc28c0bb20b1a285e705cd05af056f05e505e3125cd3c2f088fbb0bae0ba60b6a0b3202efa9c2b684669908d5f10bba0bb60bb20bae10b960b920b660b5a0b2ea70af202b580f9214ab0b,0xd827a7119700eaf875ca75eec4c7c15f2c3e1443ac734f976e4b90f86010eb02fc811cc901190a65ab0bfe4d5099d655e90f2e3c0e17f417ec17e52c54665eb2481d83c28525e58146fce767130bee0e01e092f2fdf1319961cb60cf8f047c2658510ed54b3c6dbe132c43c10e241331cb72c2f782f48b1f0bba0b9e0b620b36,0x30082ff82fe89ba442abc49ca5be4b870e72820723e08d74cba796fac2f]) (by decide+kernel)
def stopd7_2:=stops 32 [0x90a0b2a7a21a873e828e873a842288a284f2889ebe9c4f229819be8067a91821be9463fb49026064a05d97d16554cf5d086aa61cfa3a14754c39d421142794fa7152f905496fd]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 565 769 [0x80f04d66d8e2b39e58723fae5975f4d1102abc27a735e14044ba428a445ed94e3e6be3c971fd61d3a6abe392cb56429cf6e2bc396f92f2c453038d429e594d8527321b9a780792c6a987a7bb4388792ec5939f587cc57c979654388782738954f335c28f24cb29ce61e08cf011a8e65b87855673dbe65b966bc63fac578f0ccb,0x58acb125de644cc65b28999614a26730b51abd939950cf377996e5ebd1b4d8feb0ef2c92d5e1fa784b56db55f30cc7c3bad21345681e543e250d76d8e2b39e5dcf23ef28b8524b0f52a4be396c7df525f345c0900f2580786f8878233c065959e02525fbcbaf0cce71c12b1d456cd2d8990cccb2ad90560e6479851ed9132dcb,0x5dbae60365b1c7cb750756b95fd4e5b2dcc795115d9962b2e59764b52e7b18aec9564cb03eec9ee4bba4b5ccc773097553da7e60d58a6a2d8d5f28ca6e9bc799889cb1596d4bb15f957d8f32d94fccb338ea2b2d59cf32d93fc950d70971ca889dccb15967cbbcf330e632d9494cb56597398db12779338f30a43d32e395109e,0xcccca839903b53da43a67a73a089fb2d9f637fd577c4998d6f59ccac79a07951bf63c8691e822c32dfb2d58e65ae6cfb6f03eeca3404de721fed42]) (by decide+kernel)
def stopd7_3:=stops 32 [0x41bebf74330737d00176cf69350e84bebf75237d7ee886146126fa7012f90bb0c940a420819072fa890027a910620844cbebf69442cbebf6924507eaa34f9]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 638 868 [0xdda7a9bf5971e5b8cae614cf4a70dfd9d2593fbbcf32d292d975cc64687a6b84e2b3249cf32ce917199653e7980975b05c89878cf143df7aae95875df6b9963cdeecb03f9e614b9e635cc4a4601e634a7da9d96cf29d3bd2c2731aea6974196acc325de63f32052d968c9184b332a679e611eab2dd43d057d75d8cb224b69adb,0xccb579e6ad23d1a78fd2424a1db3d964d52484eff207d595af6a59be4874976c829ac799570e6b0ba0bc27159a449354958f3ce585565aabec79e73bcd41b2ccd55a34f81cd406dd5af7ef65ef7b1bb5dfd96387bc3b2dcfced731599b49294958f35fd1df09605cc0a41e1be2d7aedf74b13b3fb6bba7a4413d7a51cf32db93,0x7ad25d45da1d2df3639766db24ba96ccaa631d8e6a2aea2dac836f79a9b459b4dac8e94ea7eb5ecce84badd27a69f83ba3a64ce71abf66927253a9794bb76db4df657497515f01b791492c4e3cc9699e89baeddf64742664d5de9d0964cc9accd5599e622b69a57a5ba8baafadfb13a2221e4ce84ac8267a94e4eeee825ab249,0xdb33dd76faf969d43e152b98ed8688792d588c70a2739d7ca0792ccdda713273b39ef040f5096efd4eb6425d4b61ef2a6ef882150cc63c972f07de20e658e5b9636f512e76e59ef0a94b72ce705615cc43e71c976c571caa758e5bacb0daed35a43a73abfaf7b4fb7ba5349a3bc3a25fd2534dbc0fbbdc65db3fb50976cd89ae,0x17b4dbd43834f0b72f30455b1fcc390d150a69a6fb539d37269e1f332957c795ce5]) (by decide+kernel)
def stopd7_4:=stops 32 [0x91831821899851859849471433c8a6ba41bebf74337d00cf5231fba21851849be9c0c96f2e87d43258e8a1432585668b2a9f42ecc959ebc0bb1eb63a1b13fafdd0bb0428ffd]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 506 999 [0xfea0fe60fe228981fbc2f8f04e703fca70387ed159ccb30f03f580a092e12e5e01f9c1f941f8c1f6c01e2b961f7d50da52bd2dd3626df6e59614bafb2643f480fce10fb210f1f97523e5bb736cb71b2c427a72dd1197033d36243abe1f956e21f5d1f8e19ecbb61f8c163e8d4fa59a17ea66cc943abc1a6bc3f08d71faa6afcb,0x101e100f158eb0110060ff60fe20fd6961425820051e26204d1cee641022101e125e01e087ff4bd62085962f11101a25db4c405812dcb1012130fde0100e100a10f15c70387f94b4c0401840083ff80ef4d7917a9eca4d8e44974e24b81edf294f962677aaf39c3fe8d8e44c43fd80a207f95e521fdc6c4d3f5abca5b961d30,0xb81ca9ccab39d9c41f841e841d841c80fcb620dd2ce71106a10661062105e2882d082b159e20a4209c140388250823014410ad87f9a49972664cb4ea6381c5673b3881f081d081b01b0e3af5e201c6ac8aed2070fea23e2bc69ed8271fa7cb57881905040aa9e9e2014205c6b48bbca6070fe652255e73bad5a72ed9ce87102a,0x4e7566f9f9106a10f20e9f885712ed887708750bc439844388a9b4ab39d9c4fc10de0e21b421ac5b10d29673ab36219c21949f886308310710c210be97885d085b75922164215dcfc88570851472dcb4fea89326537910aa10a677c42885673b39cfc81c42793899621340884b06c132a6dc42484238422842181082afc0fc3e,0x8881087f773221f421ec21c4215c12f9f9a8a4c894d6]) (by decide+kernel)
def stopd7_5:=stops 32 [0x52d8236a19ebc5018ac159475f9430b353e946da59ba902b06ad4379a4f4fa29841819839bc80672918318218998518598498a0d3029841819839bca26003808fb9]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 640 693 [0x1fc36228c1c1142e7565113e18fc44e93e2274224c1e9e222c2214226c20c421d4214c2264225c12c44aad8805079f47f2ec8649544498113e089117f6e220c21fc217c20ac1b111e23a872888d088b08887d085d16e20a46c9a643238e75608890887088508830821ec21cc216c21640212c209c231c2979dd590c8a8e555cb,0x10711a611a20d86b8233c2334232c2324231c23142305ae08c308c108b707116a117e117a0d9603f25a96788bb08b908b7022d451b09b71166116235e3c10820e1ef88229c227451111a111210ee10aa109a105a100e0f424fbd92192d9dbce7b7018fc44e841a8457804568455a588a95b114e8e08870881086116dc8fc114a,0x5f123a1236a26448d848c848684858368848b848a84fc2fcbc489848884878483847d84868485a7896c24484a879120e120a120611aa120211fe11fa0e2f11f60d9e0d83be23e423dc239d6e23d423cc23c423bc33c049fc10360e6f88ed08eb023a4239c230450d9a1b09111ca11c611c211be11ba11b611b211ae11aa6788c,0x51424f424ec247c2474243c23dc23a4230c22e406d70252cd849ce5feac4a484a384a2849c849b848d8483836aa8799e24483846784a183cbc48d89be44e8991282127e127a12761272126e123211f60da60d84fcf6c2449ab5f123211ba12660eef88fb0931092f0bc448c85e24b424ac24a4232c249c24941c4918490848fb,0xc23b422ec1b6d6fb7a78963097508cf097308d50971096f09f13d7825b425ac025442524248c231c052559a0a69e25a4259c08915be1c6c244b281112c6d78963095907129e12c211ba119612be127e122211f2118a12ba12b60db223f25f9a7895916fb7129a128e124211d612ae12aa8f04528389abe09530951094f094d02,0xcc207d2c36faa216dd3578080db2582635ac12fe12f2842638255673b3908494292e6cb6262c1c28898af0e2624261c031cb622c420751c1961b755130a13064c4be84bb8393ab39f5814b64b81e5808db8f0396c11bf13026712fe12fa00e4bcb0112f639d9c4bc84bb84b6079681e14292f2c3896d096b09630254c2504244,0x98d09850c71bf12f603cb139d9c12b7e6b130601130239cb7965131ed622]) (by decide+kernel)
def stopd7_6:=stops 32 [0x220bf2c80a34784ac32a23ab8c14c20c0cc1cdf5130033d18c4cdf4a1f57f6920458f8e1240424682474680a6066fa898019ea46086faff57f6925008ffd]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 424 1114 [0x5b3a890130f0a33ce720f25c704d684d58d7038337a7fd227512cf23fac6baf4fb3f226a41e5b3db8f4b2269c5a7c7f2c38098f09895bc704013296df82694ce267c264c268c6b130e29ea2b39d9d9f997ef288061009509a1099f7be9c4ce8dfbf2f4fca266c266553c29132e0f18099500796e264d1c69c4c8aa2cf0fc0f2c,0x94ceb3c3f13760e76489d70275452dc26f44dc8679c1276cc704e98d602744264c1b0acde89b70ace093b64113a205f2fde273c09cd7bca272c3bf2c2877484633c0e08b3c04e480e3535e5fbc138e138a0e09c34782270426fc26f426ec26e426dc21e09079526742826d426cc11c412db0658b3c4d88135e0132e9633eb33a,0xd709d31599d3aa5a69370f794440628382036c96089b109ad1c5299ce2b3f090be279c276c4b86e3cacce89f116cea90dc13c210ff9489d56b0296c1acce8596754b4b298fdd226bc26ac70c89ef2737a27051f3ae4062804f6813d613d213cea89bf073ae44f299e1f9ef0a7e12278c2784277d513ba1137a579d72989db09d,0x2382280c29b879af2c500ab2c44ff84fe99c4fd84fc84fb84fa84e484e18deb89e91599d3aa4d67b3221bb627cc09ef09e309]) (by decide+kernel)
def stopd7_7:=stops 32 [0x3bf5fba60a306153e873b02bca379a5140a61060660e6fa898019ea46086faff57f6946fa19accc599ebeebbf5fbac8b3036d7d7dd77ebf7501650222d41939640bf7d]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 564 637 [0x78236420e421e4bcf870905890a330a3108d70587028bc28b4ce3f52289c2714287c27dd2cdeb8a2b0a2926289c287427d423552c2c285673eb1fa94c82e4b628952c0f1cd710f8288c2884287c28741457e65c782286c2864285c2854284c28442283c2834282c28242724270c41e08d3020dc08ce08a07028156ea6bcb15e9,0x1644297c237c163c0a5d0a5b3391348a2709c70a2309fb4b14b2d6289c44d2288427e42374163455673b3913490dc96c52ba5c78f448a550a450a530a410a510a4f338a3b0a390a4d09c5478292d1c1492011b6041d943c0e168e058b67e5c719de89272f8713148e148a14861482147e147a0a71476147225c51b806d8a3500,0xdc53b811ce96514ea14e6d7376e29a429340a09099116f1c114ba14b2145e14561e713de6b89ff4b14e26711ca0b2a35c14b6d628b428a4140f89fd4b8e0c012299c29bc229b429acce26298429a4271c81e08e3020fc45f261e070f4702c99e0996299c299421df0914c6d6514c28e53917c825b04470841e878244c2581c34,0x38522838a196b9b13b267053ea5ebabdc697c2410532852195e285c23adae6c2ccadf58a4109e507142ab700f0453685318528851f8a735c509a589a3338a7b0a7708e90165c09a533829adac527851e828ac508a5fbf58a3b0283c267429ec6f5fde2684298428e40a0d05b714e214be14661140213360e29e51c14160132a2,0xf22e9dfc4778421854d854c825db152e101a0f5610e220b3a373df1c1152a0392823121c915220e0a8b6fe0a8345d216e2a4c0723262a440a890a81026b121c90e5b25c0437c0e420151e151a151615120e57f1c110e3e08c150e150a150615020e1be16e81e14292f1e4b047682cd814fed7966b148e8f8a1b085fb7612453,0x3ce2aac2ac5548a7b71315e2a9c2a941c5518550a385153ea7153a1]) (by decide+kernel)
def stopd7_8:=stops 32 [0x80a76f34a69f4535d20df5fba19bea260067aff57ee886fa2fec0cb57a99235d789ad31d565fa98637545340a6066fa898019e8c62628df5f75dfafdd5851819ebe9804dd]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 509 719 [0x3011ea0424803c19fa48ca40e2e0f50158614c05608b715e2afdac55e8109e9c4a0e67d9111e6108e2d8887ad01c5550b2d3010e5223b727f15220547a8290543a7c903938548867f151a150a118c49fc396c9701576055c84154e154a055b855a854f854e85398a510f04788108a068093bf0559855885578556838983d467f,0x596c56a8569a7b93de08ad101e3c96ef884d071d262a9daf4f82b3c269c5b88f90acd1438d84d485608552a9f1f836e1cb4ec0563855f855b8551829534942c82b2c29dc08f7084b54d21cac1c64082b15ac55a8550828ace70565a58abd0a9f0bcddb82b24272d6f4f2d3153a139e77cd8144045608158e158a14ea038abd15,0x8a4e49fa6589cfac15e20455eb15d215b221a9121267acb15ce120e9608aef0db04c15da15ce15d627120a20990e6623b729394926c884e52d92e1c1b715d215ce1206969c97330cbbe6ca7f7926ca60ae50ae301638240423fc213d32c8ae10adf00db15ba10e620e5e97524a94c56d856c8388fd0efcb15ae2189111f69753,0x28b090b05538af30af10b170b150b1307922456b8488842985888587839baad7a2b4c9eba025315ae57c3f22c352ddf16161612057ba9cb715ca29599740482c1cce0b050228cceb15da15c621c9121e67acb28c3920b030b01260aff0afd090d085107355457d8057c815d601216960af76b07de515ea36ef8af327ef2dc56d,0x178b290b270b250b230b210afd09f92f163e0e7a097b8792c5d66382c2dac0e4d12244c21541ce5515aa24f90a4ed29dbbbd30b4c9f22c74ef9b16361632]) (by decide+kernel)
def stopd7_9:=stops 32 [0x7da8067aff57eea46fa1a6c0b318cf5d4218c6d10130764623808b50c43c10798e9c30537d7ee906066fafdd1cdf5133d7da8067a91babf7461fd10082e4ff9]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 602 1429 [0x452c1ce7064dad32d3cf597eafcbd3f27a96f9b0e802646bebecc1120805cc18d02eaf68d69eb9e7ac7db1c2bd10f116917893ffaf81730cf48e5cb99301cd1f354cd9923ac27cf326ab4d793a6949ce14562289caeb27fcd7e0090a889caeb300482017309998894cb044fca952a989b17fbc4ca86eb9e65bafb492f2a7f537,0x1a47c02aab743d09e9d3290050806dcb86ee990e31d3a34be4e04946fab3acba99ccbd3f0070b5a7f5f5024a2b999d3527d2fd065a3bd3fd030651d5dd4be590986e6e5937015e29249e93364024a21dcf39750f6d27d35d1fedf015e0b52cbd3f3de13940aa80e4808fb323d1ac7f4fa953226b981c91359b8dd643a1bea1ea,0xf3c0fb39ef03d404da971e173cf3cc737bd7fdedd3d2503c50a469a428ce1ffa7c82f8ca6b9cb0136b3044ff10a81d83c17cbae655399975cd9d8759773362f3db2d23d2bd3bd4dd57d9dd13594de59a95fdc397be6259bb66ee912f94f6e257a5015e286530288cbd46b6cce5d44dd369beaceb2ea6334e1c0928aa94fe5e57,0xceb1e90329d5669961521a24e8109257583ef1274859cc12a02017514f796e47a73d6f65e6205d41ad609c6243fc2ab48740facecba91f27fb7cecf4069dc090a025970dc99327c96c39501c229e6a12c5f6f5add1006283a7e858f880eb0a799980c78abcb752ddce6036ea321cc8932f0c901c2a7cc17cbcc3a34ef6b99502,0x33cf588878b3c8e64979e500f258901c824ff2728175559c099b2f74779a63a77acbb2f335e3ee6e93b28d4acb263d27feb3859691e8ad2f6582fb2cd2e54cad38fcab7589]) (by decide+kernel)
def stopd7_10:=stops 32 [0x1c112c75b9be8dab064c7379a574fa2984181983913029841819400731ebf74830337d1cd7513002467ae853d231d7248ca552fafdd14c20df5fba198397e824430fbd]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 583 1502 [0xc290bcddb81f301c90be907a8803ac309c3094306c03843054303c0bdc301c308c23084a14b4f2307c307519cdf726e2ff42fdd3f91f2494945f785ed83811176e8bd167335a6eb59cff1836181a1832ebd962f57816f4fe082fd42f9cafa80e1145e6edf581251ae87a8c170c150c01470402ea12d396e2f9473eb2c06f667,0x30804a8408d879c622a9c46218a1c62095e041c56c8c411461f861e861d8601b6f63c18f14396a25db981e461c861b825db186a18ce6fc94cbef03064c6198dbd0e0529ce006550792c182e1826d63024a24b5331acdfb25023e183628c310c2f0bff0bf9074c5e9b3b9ae37dabba30b430ac306c517cb35c7eacfa3044047c,0x90b2f58c4d0c492812d24c5f37d487848c4101c943ea6315c31552ecf462986289387d00c2012abdd1f781830c4f0d6e811101830c4b6b05065a592309bee658c3f0041c0125263134312c300415a698c663852dc61e800ca0624a38a14b4f31949ac28c470c3b004cc2acd820c4753dba6043404f4e036e5c361c534c0c189c,0xbc0c750831cc5281558831c52f5831bc319436e31243044efaf3b07a9e4b43245537bc881f3016f0c656b0a2231b5ce231acac960c690c67016f0c6501f30c656b18ba57814181e181a180e7bdc5d10114f65a2902de18c618c2096ac62f85da980a62b9be2758c5d007cc5bbeec2e8c5b04e316453a7d2d1c80abe7018b26f9,0x8afdbeb67d0d8c89261e3822163c292e12c3abe320c32042305d7facf4c4d36fd76eaf19020a5b78c870c8547c1906189a6fd1d807cc2bc49ca006f002656e032051f190218eeb70a728c1560eb3f231fc31f513cd3c63d863c95e05bc31dc47c46259c7427288809905b80870eb18de23e304c30249dcb41300cc5337b4805,0x324420c8d1bb7d6049421c647811294118b22a61cd89d4b3b206dd12c898204946b191619128e5beb65d191a19160e17eaf8]) (by decide+kernel)
def stopd7_11:=stops 32 [0x51063a08f20c7418edf440d81f641bcd2ca7dc0ceccf5fda297ebf7431063a9cc0db6540cc781bc023e38189b04db115c13066c7ebfb5fba19be8a5ba3882ed04112fd]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 487 1609 [0x1dce7f4d690974f6c66139aca52af016a29f41e2be5d4964a333948757816f54a1e72903de96af03f5101b1fab3438abb5a7ac9e9a1241b207bc00b553ca87cccf75e69d41cedd0f6ab0ca36a1d3d76e98d5a0980e69f1fd43d173adcdbeb368072dd532df59352996c3936a73ace260767a75a9156ce3ce2010702070a5bacb,0xb0db361efa8b6ef79b4e05bcaf008891c967ce593e8816f0a973e7aafa816f2bc7de4ebd4af1258c949b1fd3eaafb685948bdcab671e70100aa8280394ddceef32d9ea4f5b1d57816f538702229643b1c115a8d03de39d53d16fd183d2c650295ea483c6ea487240404ae35d9049b66d84ba799825754a9b6a2dae78d25d45d6,0xeb49d0a767c7d3a6439e9ee24c4d3cdf699e9ae87cdf49aa6889ac27819d6af02dea816f1416c7c5a7bb6eedf7db6b8ba744c4b3cdf6d5f34fa9b59f75e6e91e99ed1922bd3d6226d4dc2989648763f57ceff21d5f98b6ddff49abf490e8043550e07cd6e56da1d3a7c7e0d41dc7d4c646fe6229039aab24f6738ac127f0a011,0xd6b913154d6b3c3487aebd3ebfb5a698120715b38f3814015e00c58171e7859965dcdb81f301832b334d0e08b4d803ad1c10cfd038e44c5526cb75a49ec03066224bc9039351b589d9fd2f26de9f983f87ac2ecde9752476e47e1ba96f8750f0a14978e07968d03e646]) (by decide+kernel)
def stopd7_12:=stops 32 [0x18c4cdf4a3752cdf5feaa022837c27d0290820641cbe804f5220c4108990a2164248a0fd74d13cba09914c6cf0130c045238089d07a9fd7f6821440fdd]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 561 1662 [0xd81af57722600e16b2a7f5eefa2988d0391fd7bba31848066c58e22bcad39af1047e8fa71e43497485d2cde8098328f4b21281e39b246126bcaeb2a0512dba3e48fcb4c11f8d789cf61e47e5a360f7675cc98be6a3494819b175fb413a84bd7eb8f29198fa703bac09788f59b2d57d4eb6f27ae54804bc4643ac64e64d5bda87,0x8cf3cf3f7d1f59e57a6fd73cc8f4ff53f427010b86b9e79e6cf86fbe5ba15d700f2adb33cc9bae35069bf9ab59a54af400f2ab3c05f82b9bb61b9b7e085d533ccdfaebd630f7cccaabcf3ce38f3d89b601e533a263212ad9c79c44e38500629cc9e326591fd603849820d96cd77d09c40618a17c279bd1351e473662f9970406,0xb189abe67986d86cb4d74df50754759f62f6674b1d2a085c5feaeb9b35da63a83b57a2601957fd076af3b555d9796e8061679e647a6fb3ba13f3c10babaf90ed5676b0baef98e801e5517d7deb6cb68beb997eaeee79e7afd41a018599b51af7a17e5e57336b373bfe085d500caccc76ab3a2fab4e83be56db8d3bd57d08c02b,0x5500a68d78e9a1ef8eea03af999c36a99beb9e65017e0062ab9e60ba355b2d23d2bd3fd6fd95dc7ddfd13b7808711ed3e5b5b3dad5e8575e01e55b79a371a10e94eabe84601bd4f46abf8dabeed7176df010baa22db7c1bafcd1aad31b58fda1da93eabe95c5d003caa00b553c9a6dcc6df5b7ea021cad869feb8ed1eb6ee75f,0x2b4d378ef9cdf788beda18d1137e32d825378e6053]) (by decide+kernel)
def stopd7_13:=stops 32 [0xfdd18c10df5fba998518598498a022821427d014c20c0cc1cdf4033d50dd69748bd9eacfa1d4a22ca52da0530830330706fb16751e06f909b08751d1d2b7d001be10fbd]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 361 1800 [0x4c0da870f8062811c7a104621c6a1c5aa8e3b0203020f1ef09c01ca1c621c5228e3902637b4c71580cc81c6e18ea038d40894d71c0236003081c661c62071386a1bf3fde2258c17880c50e2f055df19a5fe6be22f04be02a438b438ac007900c343797838a44600e5002b5aca089bbe22fa80e27175940cb8712870e81a8213c,0x5280e50e510e4f7b04fa76063c53787c726805aa301c960dfac724b1a391c98b80b500930e4547f581b508fb0760784390c390414fef27036a578157471deb1c7e033250f0427c0783914ec108cf7e38213e03c1c860d646011b020801841cf1bfc0b1c105e00c5093817e3898e410e3f0c7065f1e5ff1bfc0b1c01ca1df1c66,0x39fc20384047c39f40e7b0e791473b8723837e78e7514b1bbe396c2f1ce600828ff1ce21cde28e5b0e471bc3e12f1cda1f780bc735873487338473287318de39842981110397c00ad0e5d53c62f1cb61377f580ad0e5b1bc3e29d3bbf60a343964068c09a5ae06d451cae3787c08d80152072a872981188f78]) (by decide+kernel)
def stopd7_14:=stops 32 [0x2e61f5fba41be8e6ba019ebf74630437d4cd74a30b30931430304fb1d19484fb1d0fe84fb3e943b3d14df5fba41bebf74737d0010acf5d0fdb0ea5843a10ac744f660850890ffd]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 408 1851 [0x3eec747874594f49f474ba31357f5bb23025a8fa63a543a4c1f1d605b43a443a3c50a72d55b596eb403f1cd64f1d1a1d1656898e9ec4bfc00ca04285008d800c20f78e8716a5fa1f015a1d123fc7438a6f0f8ad0f9bcbef17b3405a84740874285e9aeba32d015a12ff1f7948c01ca8e3be3a0c02b44e3a0553787c5df2fbddf,0xefa6f031e1d62d601bc5b4c757844c1d5a0bcf2ff03fc69e30a0bc1006287fd37eb17bdea603aac3aa41fe32f285f0a3a9c03a94209cbc1783a8c063dac4defbb03a262503221d3e1d321d12a71d06af3639ac9e1f1d42d71f1d364c096874f874d9d8e910e8d28e99e96f8e9d1ef180784ec0eb874d8cf6304096874c8025a2,0xba9abcd63adc3b1c0bb19f55f12d83aa51a63b1403b0c3b051e0b7e93c3e0205b43abc507538a13f58ec30ec1082e3a2f280e1011f539ce9fe3afd1a62f1d7a359ce9bc3ef7a03a8c3aedadf745e02b4460bc35839e81402220a3be9baea63ae4096c068c3adc06d44e3a946fd60eb502632617c75993036a018a01d5a0475c6,0x3b843b7c3b743b6c0ed90ed70ed50ed303b444f1d9e1d9a0765803c8a02e42e3b14ec65db7c03ae4bd1d5635d1d923dc57c6466]) (by decide+kernel)
def stopd7_15:=stops 32 [0x3fd05185984947143029841819839be8067a9182185184a830a35050504e502f4220b48053083033073e6095a0baa6c40a94fa019e8c62661653e5010ffd]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 361 1896 [0xc76fdcf78ef71478587828780816eaaaf1df6078486b18f070f0503bbc21bf3c3de51dee1e068c45e0f01118eff17ff59411377c77e877d81ddaa7005c8bfc77c8a3bdc3bd49d3975c21f809c877984c7789d8eeb1410060bdf1dde358eed0eeb0ee947041a84f0774abcf1df077395945f577ebae51dca1dc6f7c16982ebd63,0x1e9a6797de1be0f170f4b0019413eb2918f4926080061081350f470f450f430f2f0f410f3f463cf43cedaf8f3908597880910f3703cd4576118f33262081be23cc43cbc98f2d0f2b083ca45067802243c9c3c943c8c3c844f1e3e11e3a1e361e321e2e1101e2a1e26f7100f2171e0e11dfa1de6ac7c78884c78784168aa0f0d0,0x89c05c82b0807b287b1819fee07dc20d38f617bdb960224157cafdcdf01828c7580f347c79381ebef6263d74ec0f087a5879e879681e4a231eb6f7026ab60c142055c3d643cbc0f370f2b2bc7919deb1e7603ea01eae8c790811ea2010a26b1e721e6a1e528e13c78fbdfde23c752f1eaa1ea61ea2f7801840f1b3b11e321e9e,0x7ba87b987b881ede07b09bf1bfc44c7b68463cf7c067a31ed61ed2f7c7b3]) (by decide+kernel)
def stopd7_16:=stops 32 [0x495494043e09687d7f68a6066fa39b68067a91831821899859849a3041502ad063504d50305044d3ebfb4530830337d7f68e6fa019ea460c60851c4ca081c2fd]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 412 1979 [0xe885730afb363803cd9fe69a34079b3fd78571053fdc142807ba357fdedf1e6603cd6c133804982b7aa67e2d2a021c6d5692e81f51aec600b1056d2bf5b7c01628ea3af32a37da4ba5397e8509e2b0ad6f7aa7512dd03420ad2afb9980cb05672ba88e76fdebee35cf3cc04882b2aa4d1575f7009182b1b386892ca27511037c,0x557ef9c79c79fbdb58a7df523c6897eaafdd619015ad70d23a8efac3202696b947df302d667cb5827de6b880bf465bf5d444b1ca7894a09e7e220d4cce31a80973a7880936656312ff113a820c735ca5ff514f5c2a4624b6780d169b51acd96e34b743700de026a4d9a208dbe0ab6df010ed65fa02557c4058b32df0dd69ae9f,0x3de7bd79a32c13e9dd4b52abafbe363ae7993f3cf3cc1280791afafbd45ede4d7690e857a6ba03cc2066d1e7f5a7d6301e65aa4d71f4c05aa9feeac0cd96b9102aecfd5e02d59fbb169b6db1c29d15f0cf40fa84e3cc46d3427855aa6a5fe6b25d0a24e5f756070455699f78a71d4cd6793fc082adbed0b745e]) (by decide+kernel)
def stopd7_17:=stops 32 [0xa36d2cdd46ad43041819be8067a318218518598498a3430425025d0a45071c220b587c40b740a61060660e6fa02933d149418142460c6086266143520858ffd]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 364 2063 [0x200b12bfac01e639d8fabe6e0784eeb19cedbe14ff72ab02ae2c799fbdb4cdf55fadd81f567e73b197fd42a352d38526bb40d77dc9eacda253a4b12ff003284a24750030876c34bfe37f825123ac71df3de67a2ef81051994c779f1c97fbd47de20d731afbdb29d35dfff700c22bd77cf7d4af4afb9982696647baf5f7330586,0x7acbf3d62f0b763a685fb54ea13fb75cb755eb2a0b2c9d7dedcba899359b0d0a75596fdc4eb194e888563a806f004349852803dd6f85ff50086828d429cb9d3d30126a88995e78dfe214291d6382f39e0d48ea15104e5e1995332d73cc9e52a601e59fb8b8345a8d27d33d35f6f779f894e500f2079e02722696f76ad29d8c0a,0xb73398db0ab6f318078053404d5ee003051c657b4fd6ad3b7d5e5ba3ac1158596e34f69427d109e5fbee6b1798eabf]) (by decide+kernel)
def stopd7_18:=stops 32 [0x171829841819839bea260067a31899be946eafed2ca24266cfafed14c0cdf4736d44c00cf5230437d7fabfb4937d14b608da867af14062b05651d7e50c2cd08fd]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 360 1682 [0xcd1e547642c40fbc215e215a0214e21328e38df809f442ac0256fcd6425c1388dffbbbac652152d64e35f6642bb2abc2728dbf7053016a23214ed65031e102aa214a09ea2b2ff76015504e0801e40b96e329c421424c55e045c428c4284427d1909d109b0539387bdb4c016a2bec4818f464264425c9c64eacbff58512dfbd63,0x100f30e450e1f275f7663121ae21aaf6242451fd7190d37b04fa76557815710d146063c063cec8648862885f8a7213e008b8033200faab190cf010a9109d031c6fc08669d90cb10c9042f442c410c714d6426c538827d37e22bf7013e81c3a03d2afb924315ef8e10c310c14642fc42f5ef085d8485c885b802620ac642d4042,0xa03ac437410c443fc981b500c50243f4208c443ec43e5ec87b8f784e00e510f510f3148788131bda643bc43b4066443ac521d28e3b01678439c6b0a439442c47b8ac2a043943ef21c60870bde10df006fc0d467918437551167c7230bef121b621b2029a197506795219e219677215a2156214a2142281b5109]) (by decide+kernel)
def stopd7_19:=stops 32 [0xa6106066fafed1cdf5130033d48c10df5feafed28df4335998b33d7dd77ebf75916606dafafbaefd7eea02cc22d2078846360d72cc0a34784ac32a25c08fd]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 555 702 [0xdad91071119111711150444c508888a89221e221a221622128e43331c220ed71d7220a22062202866487da3835246b0a36fdc8ca421fe21ea21d621ce075987288dc6a3aa1ef288cb9318529ee2e232e485f6997f8ac649902f90f910ef14149ee036cbe1b8d45043cc31c99243a5ac272890dd10b516fdc72784b264a6350d5,0x724e45245f8c227a4c8a388a288a188a0889f889e889d889c889ba9c2913511331387b9085101f4db25f26b91d6a1ca692646a982c488988892889781aa20b0e225a8aa4225664648f2488f886c89b6488d8885888088949f39224e224a224622424c88f888489c1a9e0b0a565ffac8f2530a36fdc93646a586a6b5fdc88e888,0x82c888b788b288b681ab20b1e22d690a422d2d64d12447c436c48324474443c440c459c45954ef9c91636b223e2689221a22c222be06ab82c69597f9344851b7ee4bb31e115d115b11431159113f113b115709155091351133115310d914ac8c9151114f0fd10f63023b8c45524534452c08e210d554db2162d24c84552c8c91,0x8a99fd9215e231a23161d8245ac458c44b4448c2c5c89ef0889b5c8c488c388c281abe0b2a2845a5ac8958890828ebfb9111110547845dc460c11810917f009171117d10db13c853ac2917b0fd30f65051dca24291322f20471186aea4190b2688a48bb88ba8638ca48b9b589171013d3920c9021096fdc88a472a93232906ad,0x445c46acef5913b10f7371246a4469cee382460445cc455c44e4088e64810c76b91a511a30466c464d1c1aca0b2e219a62e422fed6455444dc1455fb8fa491a17bf59135243242ec44a4467c4674466def1218622e222665a246b19d9185116d112f15fd9222a21728c8cc86b088cb88caa3c2166048c984a4644463cec48be8,0x23662356212227236af71fd64514c74885f236676e7c9177114337d2f9c90ed3173ae11b113bcb2af85263290422ea228269e5e592356234e23462342233aa71d6e1cae28d670599118b11871165115f113f113d112511af11ad46e2cb712]) (by decide+kernel)
def stopd7_20:=stops 32 [0x1feafdd10df45fd8196af53246baf135a63aacdf4637523f4cc7476299814c0cdf5130033d18c4c51bebeebbf5fbab0a3033d7d7dd77ebf74c1460c2a02bca27e841458fed]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 460 2196 [0xdfe47542ac8e98a776262bc8e888e7a3239a239609c291c95391c707bd0e9013df91c526271201a309bbbb216747be38470c3bd2200c311c14677e46f40bb051a23828e3bf2200c34636fdc019e08df88dead846a44694eef04859b019911ab11bb5391b97b231a231222ce22c2228e16818f4ce80f3026343448b08be46dd5,0xe891e70942bb37e4123de0ed90a29828d11ed0ec4810f05a34708f58762bc8f4b591e70246552fa13d38043dffa25bf70ab44a6068cecc85a1478ed492bb193f91c10043c46fc11c10cbecfe46edc93f8045c36fdc08f2823c6108e888e7823c223be2392238e231e108ee88ed88ce090ee90a11d911d701a313f8ee4f7e167c,0x2169c011126480c4805191ff004142cf2eb485a51acb604d5ee047f4ef801942501ca015a23f6044c1df005688fc8534c8e880c780ef96769dd825b7b57d23d6239e771c48f988f488f088e681002b823ee2326002b8175e423e2d6477c472c1455fb847dc479c4724ec23ea4bd762991c723e82091eb047cc47c4465c46444a,0xb88244e244a4c74242d5891189108090f8241a8e3a32121d121b12196b07de1217121501476480d1cbfe25ffac242604558920b120100414512fffbeb59a408fc9d290b522412174e490885df04c241e2412241a100ca8277525d9401860086842728dbf78c1d920b1209260444039453fbc021a4c240e240a02887b80dd3ab,0x14915891484]) (by decide+kernel)
def stopd7_21:=stops 32 [0x1c084d821c637d7821ed7820f37d7821ed74e1829bebf74830337d7ee8e6fa899ebed4033d48dd5fba314202e5874e9f4535d20df5fba19bea26004c10fbd]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 575 726 [0xb124912f09238922892181cc62814294be092f0919b5bb9193448fd70f7f0363d5294e4ed249f29a6ede7985a64f92482247e247a29231122d5392151213123b123912374724491ff2636355d7404891ff2be2b9246a4c919891882432a71d920700d2b31c245e2809245a0112d244907890289524a22bf7d6397c047ec362d5,0x50625021d927f127d092190175f2219024b295e49288493d893c8a49dc49d449cc49c449bc49b4528492450a40cc3f6c3e04310c8c70733b58d976bf502724d624d224ce24ca24c624c224b224a235919b10bd1ee03d446be036551e125f08d9311048984974496c496403644092f092b892a892989288a17de26124f124d124,0x5e255a255621f2255224fe24e651e4931892fa1a9248a1c5a371b36ad07244cc450c43e449124a244a9c4a944a8d192891271125f507204a841ef09cb184bed325c929f129d126f0929b264a644a5c4a5443bc4a4c4a444a3c4a34fb49289127d126d6b24c208ce885f81fba1f0624861c564c6ccaa4a2d1928912876b1250a2,0x7b744492bb125b5392b512ad129712794725491331b8084acc428c128112671253121b119f08422c40d4464ae40f53023aec39a51c94641b42a326a0494c5f256a256e252624ee2452249628b91b3e0959894e88f918cbb24ca233e0427a728b91f0a12dfb8d9d464ad45255225262f924c92754d7246dc4acdac958a4993725,0xa24d624ba24aa0911890e8846881b81eaa01d461cd606d3ab1c25322516258e22ba2292236e21822912912c512c32ff44c92c112bf125d1255127b122b124d0bf8da51294892b5129712bd1bc708db895789518955894f894c8945894a89418934892d891088948a43043f7c3e1cbf97c6d1aa53bb1252a2d0b2456c985394f,0x11e12f312f112ef12ed12eb092e9092e7124f11f510e1472908f10390fe30f8f051dce11ed93fc70287178972849f240703825c625c21792df14e24f923cf1c0a1cda01c0e1792dd12db04b64525ae1d7a25aa11792d31fe12d13db2493c4b3c4f931c259a1792cb051d7a1ce63fc96485f1c25]) (by decide+kernel)
def stopd7_22:=stops 32 [0x1fba41819be8e6ba89801233d7429e918eb93198d2311a53ebf74530837d7ee8660e6fa899ebed4033d7fabf75237d0d360598c67aea10c63688c11708c0fd18fd]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 515 2426 [0xd08592bac1f7883a444e60950100828a7bc77cd39e27e9ff98810506b8be65492b590b8a129d5bad1e7fb887c4dd55da91f27f779e0e813d38b8525bf78e014156731d40708a69a8eeb77a200c54687a163e203ac29e6660510f7b6c94b79356c85c300e1173338c6680c567544f3fdc05e63b5cca80f3c40f9ef23a8803142f,0xaaf51d01c21deb024a3c263f6353dce5a022041425a71d97e9cf1474102228ff33cc4415ee5a6973a4291c4eb96e66190b5e485cb16a041404cdb3bc3bcd2bd39e63a1ce9feb3acfb989af5777749b94924139f114831b4cb321ff42495d485c97fe8105059691e94f72788ba9fa0bed5dc85c72b7589beabe90729d42bb9a90,0x3efa80611997f801942518e011b0226006118de6eb27d6de5df92d992173c5369c08faa5fa6ba11bba6b3af3b8bb9835da26e6b3e255698fafee5ed6da047c4f576078407247bb1aee8803ad99b459b2d05f2d6d4b980e11bd8721735ed25d9fcba92f64a5ba77b18111145293ad3a04147fd59b527282535781574fe0847a63,0x217549ecc340e488b9a8275a993b39a644c93d34fef03064c9890222030616eb3a255690ae14bd536ac85d33b4020e009293c6e68ba2250a3b66801945403cb4e4d60d66804cc2afdc12b4eed3021a027a712dfbda731a6060c22046c37fd69c6a58c1aaf020e3c66a9d7333d29a6384f4e1ef6d3b3a42e8a9fde060c994d318,0x1351a5ad]) (by decide+kernel)
def stopd7_23:=stops 32 [0x3fb452fd7ee8620c753981b6ca8198dbc30355834a118d84057ebfb5fba19be8a5ba38836d78382258eb73064c733e8a61060660e44c0a6106065001c10fbd]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 513 747 [0x10cb0ff30fa30dd35490a4270e2709c2a9c55fb91bceb270626fa1764db44ce449cc49c4498c0ec50e9108dd155fc990649beb585273dc9e40f21381137f48324df4fe4937d6b26f6578539393371335132f126f122d087bab906758dcf549bd87ee47649b44984468c43244de413937714e23fc43e842bf71d1ed7034837355,0x858de79044c272639049bb84c8cf72139131baa13972622911d718abe14b4c64e4c4e4424cfc48cc46a4433c16fd6eca4e445393dbdf69272a8f84e4c4dc449fc56f23fd22bdd8235bc8139147c9c889c49d85393933d123153c5ef9271e2869271a271657c8724e2447c9b7893e88d39d814a0d5723ac9c188f933b133111a5,0x76a268a09d989d884e9fad5f1a613af464eb44eac4e25ac8af89d49f694e5a91bbea93a7024e944e8cec9bd89d0887789cc84c6eea3d6ec8c9cf9377ac8d589cb87d386eda38f09cea5994c77ac25121bb20a5b27368df594c9cb89cc826f2d626089848ec70e97118375d55637f8935c824614a7b8b8947c93970ef5cb93114,0x2be45908a0898789eaa45928fbc487a887c894f849e489e9a9e4f444edc4f2c4ea44a6c10f12b1bfc0491a4a727e91e0912dfb8e3908cfd23794179c4f3c4f344f2c4e4f244d1caf9164b1cd124ed424ef27b93b30de353c6f0a4590447d78825a779278e278af7a793c313b113c104efd02c93bd13bd138f6b27762772276e2,0x27ca27be2722d645844f2c4d0c4ef20deb05e92bd337d71f8c9ef9396a49f189ef9d937d13dd10f940b24ef437a42bc9f0a38025d84f7d1a64f744e844d0446c43054fb1bce2ff15824fe13931c8dbf70f793dd13d753934913bb48b2af2689239e27b627b222c227ae293b9]) (by decide+kernel)
def stopd7_24:=stops 32 [0x30cccd1a331446d5fdfbc521040cbfbf78e5fc027e91042144241869fdd04c8a63678c12f08c6c3c2bf5fdafdd14418e823c831d063b03ec833ee0506ec10fbd]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 413 2527 [0x3723d27da27d627c227d24248c5637f814015e00c582896fde7c9a4a44405fae890bda2365d81e1018327f24f844fb1c70075a384e0e7a467b8dbf774c8060cb2491d24603dc207d56e327c603c227c62eb49eda9c9e79d74c190f7a7ebbaa42f595e055c4fa4055c509f2a3e4f952d764f65ef279a27ce77d30a69e66af01a2,0x1f64fcc4ba13880c3142f84e7ba150693dcb718c89dc7200e1082c818f6b104925d1327f2d600f35cb31fb926da64fdc4fc45bad7a7b796607927f633fd6012d1ec9fc81327eecff5c7d3025a2fdd6e3a012f527373485ef06e13df13ed31d203cd4d4c9fa9d9fea0f2012f5cf213df2c724fcc04344fc44fadcd27de8c9ef93,0x82a283e10fc28b8aff65074141b6bca0b8580871411140f1405080b12be19419141714150b0016257c41618504c50440500c5004500420bd421e13ca5281e04638225034502c529409140714051403014014709ff89fe8105e3877bac4c58a558dfe22634f18031432cc96fdec2911018ab8a42fa840e63fac07084c240c7931,0xa148a128b7fdabe0653d5cd7941905171c40de9e0bd450594276bca0d8a0f83f0429fec3284e16508c2be02c450942ca11ade504cefaf15f282e11639febca1083282e0d7e7f4f0c0fed5f05eab7c70587af2]) (by decide+kernel)
def stopd7_25:=stops 32 [0x39f7a3e1338f6415f28848f8d299453187068ccd51a46f414bf9047df1cbf804fca10d1924fefde29032fe396f009fa441094c22da94be1a6654242da80c346b43337f]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 282 2576 [0x6568f09e5104250fc0943d094a1d8a50e40bdbca1b9dc48c73fd78c7afcfc105e6b78087f7afd7bb286a2866285e04108caaf94371435050b4231c272782f302c31561433080850c4250bc50b4250ac319af8ca3eedf572919411b7e3c10110c63918b1040de9e0bcd6f287f61c607028520c9a67fafa7d7d955c038e5be31c,0xa2a9594570b28aa05cace14a298a288d944f7bb7c032d80c70a24728bc70a2062c2880f75be01e0c781c710f74f289a16512c2511cefafb7bb289628b0a5cff5e155f1636f1765114051016257c5ebd5f2abe5135eedf057cb62512c2375e51242c0438a21831016257cbaf0a238a228288628180b28821]) (by decide+kernel)
def stopd7_26:=stops 32 [0x7839f7dde91a4731c8fe2940077a3e1c683f1de921f5f47103c8e13f8e6be0047a3e6eb6e1fc03374851bbbefbbfd61463a30516ffa1854688eca2028d2e27f10625e8a1f7770916ca3fbef428ffb]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 270 2603 [0xb9e951a8880dc4547d71d8f35f1a813ebecba2e309780e2c63ae3b1c11269b4a8d002b99b511de5014e016e10476e3a075777fe043c00b70ee63a52fdabb11469507685005e801461236dd0f7df95762eecd36bb2bb81b754a2015c0b0c638ef10f0dfac73377778d45c0db81538974a47a06dd505aeccc0a5058620cf067854,0x11c0ea4609bc06dc091941378daef2a5bc16021c6d02880b12be18557ddd1aa3aeba3503a93dda549a7fa9bae3a5cc5d409c2788878ce052403752b1075e2a4eb6e836a8d003282d45c71c77c7801840484038c8fadfabf8d7a9ba2e0dd681b73b01ea71d8db740509dc5a2070c526a4e]) (by decide+kernel)
def stopd7_27:=stops 32 [0x9054a05d53617f10c24a1bb862a7e7c8b7a3f8a420819072fa013d48831042264288590922808d41e31f5e7a468cdcbffa1440fafd338ffea72ee8121fc33051df1de8224ff7]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 372 2630 [0xe381c33cc286f92e01c28f399e6539ae5b9752a4e0711084a19eed8f038df8f3998597ef998d4b991d4295330df2c1f7809c9de1aef1a81af0351a435dedeeca2c28ebf3f00f05a373fd7bb2d41b1c00de16af885101eeb7e3c116bbc175d070a039a0d8937d81c704d7853c63998b761d5d76379d777631bbe85abb91806dc5,0x6a3551da93ebb382c3b75f84d4690df698ea8edbc2dbabd1a099fd65d4a83365a4ba006f0855789394b7c970e1cf5101b1fa93438ab404b694ee68bb4fa91fb736ab79a14a01d5f2e79945696d8f0a500f9ee93ccd1a77b1c281ea006115cca979e73b38ef03d41796e584f503d732689f92f29d8e57300568e7671de07acb77,0x1b00e120d1cf7eff9b4a4d06ebf3d3bb673df051befd4a81c4a553d2894]) (by decide+kernel)
def stopd7_28:=stops 32 [0x36205497f1099bbda4acf911d404ad05d57f7efd8bf8548ef2831bbbefac5fdf7cc3e40baa6c40a92fe50b3777df64bfbefa07c89ee1612e3e4095a0baafefdfb0ff24152ef]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 302 2690 [0x1808c780e04c7a7ff077823be095113763dbfe1c341768efa633851e7069b475c05c8127d777ce2d4697df8c10faeade6b382c0f331a918765822144ac7ace16b9e662d22decb0a82ea6edaceb382c318f3df375bd77c44178934da9aee89b8bea235a725c0919dfa81f83ef01688441145b2e1ae1105ef8f2a6c8c1024180fc,0xaebf39355a02b41cb4da3bf50c5bbe756c66d1df289585da84e50f4f518ed9b5695cc1f77327e78809516a6e37680d431a5a81445acd0aef284531b0229826d35d8086e39181b5db1cafc868beb9958ea066d011007666bd00538a88e62f0a8a6cba3bc1799]) (by decide+kernel)
def stopd7_29:=stops 32 [0x660e7cc12b4d84002a50fc83073e6095abfb102a522053d3917f14c0cf9afec40a92fe019ba418dde12447c87660791c17f20c1cf9825682eaafec40a92fe00429b8a6067c98fdf]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 349 2659 [0x4abc8dc654d51c77cab88ab68ab48ab08a5fa97df35c2ace135c0b1872ab637a855dc255d45594557c55cc55649d4ab88aab844dc4fc44ab7842ada0ab58411313f0ab48ab38ab28aaa95c4ab1875ca2156146557c557414586554d2fefc709caad8aac810aab858195551553031c0752a87fc2a9e2a9a2a7e4ea1551153d275,0xeb1cf60256642565cef2882085654528c704d72c61e9d5938860b10182114ea564c5644563c9d42afa2aea2b1a37a855ec564c562cae18bca73958715816b80b9157915851591062cac489c5eef9cabf812b060f1958f158d02c0cac58ac48bde4a856704d894a8954b0561c15850882072af20ac18ac08abf82a55f455ecce1,0x56dc52b6a28958d08eba95a915a115b308955908eba856c40555c1eef99e70ad78ad6804a231e15ab15a96b958b15555380e757d48042c569dce0b0cb1e149e56940e7415a315a17382c31d958915530538f3df720db40537959f0f3a752b3a12aa22b2e2b2a2b364]) (by decide+kernel)
def stopd7_30:=stops 32 [0x3f78e5fcced0a253f2dbd88e6c2cf4689650ed502d57f233d89f5fbc52065fc71de152b8694d21a3ab413b3fc2a4ce51f453083033073e6095a0baa6c40a94480a3007c40fbf]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 384 2780 [0x31e1456ae218c723165286f37dd263fe7769f038c39b9369c9e30f6cae6ecd769f5fdf009ca3018246c36dbae3f51287bb7a88b566c6a26d272fb57b38cd1a975dbd440dcb9e738eea214442894a547752d38535dff2e74e04a5afce0b0ca3ae04a4044d52a218b2940409ddb7e3cead86e34b775e9ed44a0bfbaf4f6a22d59b,0x581ab89f2c78517104457ce9a6e3ce9fd701722ab8503a8b037e0247f2feaaf50c5b0d37a87576a63cf1fd75c05c8479c112eb8dbcc43d2802e407ea39e74e1f5c05c80594874ef537647419b89a9f18e3fa94dd419ba3019bb7394e3f1f878f9dda7e30e9abc4f82c17673a8baf7a5232fca98b53f1f878c128947f57232d82,0x13e2d4dd65d77da9da72fcdacd1751fc8f4233aa119dc3cbb0c7f0e9e655de04a4536abcb79ddeb81291994a701dab839e7d726b34329d9f9c3f8d076a2a5fd431685b6a7ef8298fd]) (by decide+kernel)
def stopd7_31:=stops 32 [0xf85103ebed0e497f10320cf7819d99f8a3de19f103ebed0df97fc4bf5fde19828ef8e7c40fb7b8387953fbef8a5fc32be384ad1a2c112b468b444ad3f8617557d7041d68fefde2908206d8ff]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 353 2823 [0xb23e4bbb73d89db3d0a50b180897e054f858f97e2d675d7429ca21bea0e65c74a7d3e6e2f8c732355d0e9c58553e3263f1d8d7e8528650a11820fe31c55d0c29ca21bea9f1931faaeb6ec2ee4e885fb36b4f51a88d76cb479a4fa0f24153e2d3683c971524bb5d7017210cc6c7d38fd3e5abb0c3a65ff380f25ae50c045abd3,0xa7779b44875593cdd5e8d2a653cc61ca89b59a53bbc289f16fd89d0a70171ff3320ce40537d463fae74e2c067206a6af3de5a98d13757d4b54ca29a93530e47a1b530f54c395116d56f5d76376d7407bae3e4415614bf12820963952fc45bd75d08f6e3e53e0ba737508f608c58752fc179b94bfe75713e206fc74c7e462153e,0x1be81ea2d8e9b98369a53ab8fca5fb7ec3ed1ee4e8144a0f95ccc8088fe0da681ca6ca4d16212a45d6534ab]) (by decide+kernel)
def stopd7_32:=stops 32 [0xa6f0d23cafe013f488217f288fde486551c1114774a6d0a6b4148410320e5fc027e91042fefde517f7ef242228d1458a4fee8264531b3c6efd0febe1440fef]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 282 2841 [0xabedf4d5f67058862165373965104710964f29418e086cb2a8a52ca68f0d96c2ca20292c4b278b26bdf0483c371c2940a2e24b0a75625fc7e2c3af3a14e29fe46419d80a6f2c9614fa7c3160cdc31f12c9206760d1f4392937cd28591c59146d023d03011091600d78f69b431109167690eacea71f2c920a591c0993f2590c35,0x47ec03784329180dbe2088ae06462c049a9eae597c19b0286010c58165b3382b27bbc0a022b965d0165b14ddb371cb71c371c678ef2eb80796059642c407badf5728abe16f8c70d9bdbe50329eae6bc970425d3cd8b4d5f2cb24f3fa7db4c3abecf6f8e0b12cae962e9]) (by decide+kernel)
def stopd7_33:=stops 32 [0x66e91bbbf9c9286ee18a9f93f8a60ea130f9ec314aabe86e29cc7f10af9442452a9fc56cee53f7056cedd1a24d5fdf7c52fe195f1cbf804fd220857ca10ad9240a40cbfae297e32b4e2ff]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 291 2863 [0xb7bb28b0a5cff5e56de2f5e479fdb0a47c6d8ed1acd868b8c0a2002c4afd5d8bd780b107b62f523b79b430d7955fa8b2e7faf0c45a71f57edc735e462c37a786ef5e987036700cfab9850a6d168d08e212c9f5961b8e08208543310972f077504a83511de0ba852db178f871e7f4fb6cf4f0f5f18756503a81b283b27dbc3651,0x19c269463831e37e6ca89879510dc70a2563853628cc88d48352329e1d38b8f13a78ec45a36f87189b046df10f0a18146389d3ea541972f2a5a950a7376c5c1a2d268b1584b27b38828d17af]) (by decide+kernel)
def stopd7_34:=stops 32 [0x14c0cd7c03377eba418dde124443c8e13f9060e6be00431b8a6066be213377b49593f8066e98a3777df58bfbef984fe21850b3777df64bfbefa04b0970bf929830ff7]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 223 2888 [0x10d82d8e1b09a6ea4d3613d731004a6d7e3850f7452f54f6384a48549492d4a257fe06c0463826c401aa802b85a6d0413bd51d04e7051b0d2da4dc70a3b53d03a8ffc0cf76386c06a4d36886ffdf951234fd0415d4a944d85344362349a674d4d80d468b6a00fd307802752ea5028c780294c1e67e5807826cb9f0dc786c1375,0x685e4ab45a17b398c70483c1e7959c1169b8e56382d8f0a2ed3318e1b063c1364fa83b1c]) (by decide+kernel)
def stopd7_35:=stops 32 [0xfef14d7c3ee6103ef6d1899047fc0cfc52ef0c41afbc0d398f0378987ddda6671fefef0cc14b7c7106def07044b1d6e1d30fbbb4622391fc53083032800e63f20c1c91af8a7a7298ff]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 175 2905 [0x4b658b648b6181c280e6818e30e949705de5b240e142080802211b670872288221080792e9ece20b0126a796c716c516c316c114b5e8b5f8a5aec5afc5b04037f0871cb2d7e28209bc20624606dc094670b5d8b5e8041096af96bb00b107a868ba021b19a22b03616b915271362528b363c363b4d9b036080e7541c28a186c4,0x16c7465b345b156c4b668b6584037a3cb7e5c785b2c0880d10b38d386556512d92]) (by decide+kernel)
def stopd7_36:=stops 32 [0xcbfa24009fa44104272b8e94ea1a3af4247f89c99ea7d0bd3bd4702f4b551a2d343bb414bfbf7905fdfbc320e5fd12004fd2208428848ff0bd25b5f5a66914ff]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 313 2919 [0xc6395f7cd28818ad5c4fb345825286f37f8e63fe7280353e2e5c1679bfb46a8d289fb6a4d4e3e9f29567d7deb47f0bf29b0ea07f7efc97e150f78d8ff9cb1e065970acf15fefdf92a2d30e018b8f059fce20860b0da086fc69efcf385118f045379a85cc6a01e6608cf8e679e625463c6789440cb7b3ebca021403c8f879febc,0xe77629f270fefe794d5e062e3882005702ec044a2d1282c307e890de8d39c46382544b98c71c4c9a1438b8c7f5729183f8c78515ab81918b294379bfcd31ff3bb16060873736c703854a95d9738c429be00cf0351a9f34a6d67937dfc723fab944bf01f]) (by decide+kernel)
def stopd7_37:=stops 32 [0xeff58518e8c145bf4061505b2510146970bf946ef1a82fd244769fc82be893f28848a3529dc2d087050467d1a27d414bf9047df1cbfa24009f94214124814bf9040c272ef]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 281 2943 [0x2bf894eecb908a2ca7274f8b9725038d02fdd92fc97ab8a7caecb8b84b8382942fbf3180897e2d3e5ffc122cbf9797237bf8647f02fca6cb90ada9f2e3e165c6c5c54188129df1497e54f971d0ec4b8d80baf979c2e322e2e0b8a8a06058e7c73ce5c4d19711025c3c252e1a2970b1709170712f2a71f28718c28fe27c3dd63f,0xa4dd96312e521de03eccfff017a005188c8f4ffe01a313ffb11d963772e4e7654ddd3b90b948b939df4e981af0ba6920a9c1970b025c34043126ec63277786f880bf021bf1c1f7ed48fe194d80782535806501442814404595300308a318860fe31e2b8f0310a50dfefdb98fc4b91859721171d17193b9713170900e35ee4fbd,0x77035e016e0c772e1e04b888051]) (by decide+kernel)
def stopd7_38:=stops 32 [0xc44cbf945dcb1fefee276a11fc264531fddbfef1bbf4a028fbeb44625fe80a207d7d68c1ae87f0ca1c29afeea08d1958e47f14c1c89814a00afc7246be791c27f1cd7c02b71051bbaca0df]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 323 2965 [0xcd02880f7df9c97e197e31fd6afc952785a8fb41adbeb5765dede11ddacafb85a9346a021dcd06a04736b075e0c2379357a7ed9024201c62bd4bd073e2f881af0bab725fbf74bb01ea4dd052743c6ee0d03860d5a9072e4c1a83f749ff1657a9ba14080a358abd206bcb549577817ee9014e016e288651da6e85a85014684ddc,0x703881af0b42ab65aee4faef0221bfa98e06c7b5035ea6eb5dddebcc8a630d1168443140e3e9e63ee2d29b45bb65b8d77065efe244a7760b10453e22f5065e23e334b5065e762bba1d3a96a0d0244bdfeb23fab2897e03f80c705a062b113e11f9fb493fb0de518feaec3aace874dd943a654b556bbc5ae40db853056182c49a,0x3527e78ef8db77945e3be0226f878e5b049f5ccfdf1b66b847ef8eea05d]) (by decide+kernel)
def stopd7_39:=stops 32 [0x208315f28859092281ed447f1fd73d3f0b7414bf9047df1cbf8015f4fd7347f188995f2842be49029071fe4ca517747d0148410320e13b4704ed1ed172c29e57f00276bf]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 359 2986 [0xc5d885dcc0977108ef12ede165db452db17038fa6176b0b82aebb0c4bb3812ed20e986f808cf08d5c2f9194bb3a392f2ebe0c19ba3e74c825d9436c3370e5d8c22ed87e3bc508916217615b2a6af2975d141654c3975f7b17ab8c6082f118e539b8bca066be50bf1c970bae8a2250379794e2d377c160614e72eb6ac7158213c,0xa652f122f0e4c5cbc28a187e0aca36d3e065e0c1cbc080a17c371c0cbbf84048a5e019ce5df455606e4f1e7762c0e30f6c5c31169c7d5fb60502dbe202cb71977d1af765de45ddc5d742c01620eaf86ec475e9872ef602819ce177905dd420bc44710f64f2eeef62060065096c43c100cbba95c6382f01238e00cb0819187b77,0x1d881c2f020cbc8801268c105e51174e01b916305e994bc783894bc68a084e5dfdae04a42178b0b]) (by decide+kernel)
def stopd7_40:=stops 32 [0x40596fb022d4688d4b2028d2c2544b89fc830336f006fc9302c7dbdc2480e8fe29b78067efe724a1b7862a7e4fefeb14c0cdec736b00ced230630431330b3091c607c0ef7b]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 254 3017 [0x185d079c2bcaa1b8c1b980989de71e142bb82891a7cb6c2ba8b78b51b8d4f8857311d73fd7979bafcfc2b8a3f0f6f9d5a7fdb6c3856f6bc1762d26cb42fc0e15b519984d86f3439c03c27856b2baf342b4b3d685672be7cc3db97ce3ce1a1595557cf0d0ac69685612be7cc3f0f6cdc36d870abe332a679e718555e79e798bdb,0x9c2c38066aa0275ad6680a567c9c2c295f3809d00dd543dbccac7ae0b0e381f800b96b944ae71eb80b913532d43db61d370afe2b1e8f3aff2f5b61cdc01ba79d0aefa9857d57dd43f01bacfd9b4dab27808d632309620b3882c30a0b3c04488e5b3cb6469f0af6a8b75c]) (by decide+kernel)
def stopd7_41:=stops 32 [0x29819af8067eff710d7c32d5fa648d7de26b4c7ef77fd63de9980c3eeed1dfa647f0cdbc01467efbeb17f7df309fc530736f00cfca36fcc599fbefbbfd9166be1b6bfbefa060ff]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 289 708 [0x69f02f1a18c39be65ff45fd4bf8d4bfd8bf18bf98b576603460145fc44f571c301e30062faa1a980b17f917ef6bc6b260345ee52b48218b0d825d644972159ea63852d49eb29c980b67cbf6a4899e249eaaf9f3e60241ed980717fb1805180317dd180117b74bf217ff0b0d825d5c4e7215cfafe5ff45fed2e17890178b173f5,0x4c138a5b117660b4609c60ac1808904c846ecc148c13932659304a030d82f5484cb21b07aa6659abd32608d1953290ca56d8ef10b2f4849821021204bbe5a424c0f81df303af65f6c605c2052981b18132be78f0c0b8c0d8c0781d81898193b94192a53ac618170465dc436e3f4ea605418130218110944596383dfcff58ce75,0x17bb2758cc1d8c1ca3306e4ea60b46095cf0ca2b3042aadd260d55306630623056305e8e2b305230464d2432949c981f5]) (by decide+kernel)
def stopd7_42:=stops 32 [0x20c0ca00398fc830735f00919ff2608bae1fc530335f7db8067eff748d7c2cc633f88c11a23d189fde087bcf2fee9c36f20c1cd7df6e019fa46ee30ef88601727dedc103feff]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 304 3102 [0x51780cb0d371a6baae50b7a46b0ee6bf83b75351b8d5fc63169368f41db97f2f85bb67e5ca87b658688ab92e2080a105b9462fe8dc680a11546eb4dc2dbb3f99b67771bffa985b50ede7e798cd97d1059e12da2218b0ff802531ac2d9b5f3316f38ed1571e2636f3668236eb98dbcca8361a0245af93a7cbe26c197809119cbc,0x5d54be9450f6bf530ba6013a28b4a3af809ce039d5b61d30ba2a88200194064b940d0844a01844dadd4c2e7ab1e349b5370b9a8f329f441a08033ef4586c00dc8285cb0dffaebe43a08b79e06e443a18b39e44c885c95ff041a4f56171c73b1c4f74a19b8171409379e06e54fa6ed870b86ad3ef3c16212e50019617950dc79f,0x152dd2fb0bb657ce051e7ac36aac9fac2ec8af73add56090320be7d6175c98]) (by decide+kernel)
def stopd7_43:=stops 32 [0x1318fe290820641cbe804f5220c4108990a2164248a024d3e84ca3c608d0d38ff7e78a20dbc23d031d3fe057e18536f9c9e182343ce3fc30e6de1129b8bf806028fbf]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 402 3139 [0xcfc5a1c7c5e2e891e7faf772d025e2cf730e2dac62d30bde4f949b557cf9f8fff458db0fc2f683d80d01a2a7eb0bd6571a617a56c3d979dd8095faaf9c06e8979069642f3a3176eb5675cf6c741012613e06214b4f01262a31809353c57a750cdc2f099a18b8c9c2ef95f3809d0943f0f6dda26c634c36e36ef7585dd57327ab,0xed0d9403abe5cf328ad31b1e539b00f824f3346893943607a801845732a73c79c0a07a82facb037503d732692f00f2b9802b473b39ef03d6582efc723899e61c37c03851e733cc29ae043f4b2a54d81e388cf10f038df8f39985960fbe3b55f393520c5c85f50b635fe1b2f6ccc90497913239691eafe81d6de05129ca47e1af,0x2b1c37c40d867058195f84b8f05a6d115b8d2dd4ede16dd5e6d0a6f3f079ea95046bb48f400de10aaf0e09bb7c39ea20363f506871368539b9693ed3d357880b5548fdb9b55b]) (by decide+kernel)
def stopd7_44:=stops 32 [0x7df77f9828b7ce0c2a342e2510226bf87090a166eefbec97f7df4081469612a25c3880c141134fe29839b7a260038cfc38503fc851bb8bb9fb247231f3e88997f24a1bb862a7e38ff]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 313 1038 [0x62dff6641c159e199050ba725fb8957cc818c7cb3f105a37e64990118f72be20ad1c288149e232c414a394e51597dc4658827098ff1b11b5903f00f39cc7e8c7d8c7c8c7b8c7a81031e207b083f06da43db31e6a7360bf9920d104a63c5ee2fe648cba898ef799263a4531d6dde4c768c7380f1c4c4eaa11ca63ac263a4626d5,0xc8c8b8c79adf9b218990b026454afa72c7b3828f386444643c09b03991318ed338b10fc29322202f72031521eca107e9601e14a643c629c20f4ce0b0c86b3e5edc062943d8c20ed2c115f362642c628c20e46424063f499441aa39ef6cdcc50841995f0a6f9f6c9104a64146ed8b9b820c45be6cc7f8c7d93313e105e3212320,0x1939193714e3b0a264d4649464cdbf9931192f5382cc96810c958315a26d91ed2108af0643f3ed92064a5e0c94c938c928ddb17373156108609b643f7b2645c987ef64c918c908c8f8c8e8c898c799bf0c8d9582c38f2bfec24420bdf774e35b21cc8]) (by decide+kernel)
def stopd7_45:=stops 32 [0x29819af883898fbb98485a4ac710290820641cbfa24fdedc027e9113070aeebbe09140520e5fc016e1fe91772b900c141132fe29839b7a260028cfdf7ddfeb0a2df3819eff]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 332 3229 [0x2bfb1f1dcbaf1eea5bd103afbe4d36afe93d5d866d57ca9247b98a96a13407b88e7afb1ede012a6751d0d89af23cd5c0b1c1eda4fc1bed5a26f82cd0423d290e95109a23d27d019ea8727d36525db8b69adf8232c42589b6d29d04027ea8879d38ee0847e80d943dac2124029c1ea029d50a9c6e8847003650723dfff187fff5,0xa2cc1efa6705852d84b8f00ca8a4b0e029d504401ba968808b97fb2c42781aed2db43600cf094416a340d83bc9a436589b12944daad8f0dc792ca73b39444002b8cf32834b008f7b1ce0cd21a21e4b00ff0f2599842302339510a0095198f3853d658f79053753d89f8ae31db13f00c56535e13d4ab392e2c286f963ddc6c9a,0x35aee6d38653c5d1efe10aa014ee696a6d4f1744298b53ff5c3d1]) (by decide+kernel)
def stopd7_46:=stops 32 [0x20c0c6007071f1f860a0830735f44c007121f3f5a5014f4e45fc530335f00adce24187ddc8547f7ef847fbf79c888d08aafe18242044d2f9e4709fc830735f44cfdf6e00df883890ff7]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 349 1067 [0xa662465fd53336330e57286e3e2c9f8851670ccc8c8285998d0608263e249f999b19992fe5f045f31821f0ea9b8e7bdbf824ccba31f0a0e66146e62fd5366654664c6644660c5efc998bd0f8354d998f14cc6846bf8486c32ba0cc58cc48330e1606198519836be5ef4062ec03e055fbe6bc9133021619b00f2a65fc2d31adb,0xccda8cd9b9e5f2424e63243e5c21cd2d9cfda4cd680d94a631c21c466ac65e40b10ccd88cd7ad8266b4ce66ac1437cb1f2a362ccd28c998cd488ccd38437a599a519a37c92668519658f935b170e58f0ccf8cce8436a5c78217c7098c502f2c7c884358a7e3e49d5f0b71998f198b7ed2660465fc65ec52f8601f1aaa7f32c9b,0x96b19511b337a2f9ed663543e84220dec7cfbe99e732120d85132d2f6634c220466ec65f466e4659c653c5f34998d10f9d087f1b2941043e80428614443d8a0fed22ac10ed85f63e6c023f4c99b7261c587ceac04132ca166c4cc67ad8b887919b517cb18cd0f99087719b13b99a5199319b31b98cb08757c9266bc2668c0b10,0x330a32def66364221c670c267051e14cd98cb6858afdf598d7088519bf19831]) (by decide+kernel)
def stopd7_47:=stops 32 [0x3a1fd7f79c1440fafb42f241018e5ff033b1c67e26ebf860a08995f14bbc3106bf393f8799fb0c7311f3e860a7f7f78631c1c28fafb42aa3fc7106dfb8e27f0c1411340a61060651c1c88f80c11003828fbf]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 308 3298 [0xd383db16d45db4d3dd87dcdd101ee112200de2fca214b6f963951f520e5b6987b63704bb477d4c111e0687b1e7010e10440378116806f144ff427a70d6021c5a86056d6f111a8e01352bf76e021c2096a6d593fdabc44599d5806f3b010eb701a083a1ec7d2b9c10d5b5e8539c639586aaeb9e9f53afaf47d18444a386ea7bab,0x8a52be1c9b6c03cf608a34705888d0976f7d7ffa2284af9e382c1b6f0292564f3757889f076f0582e9abf9d5c4f940dc7d7a3f028e612d0c5bafa2c0da98fad47f6f0a67e9fee889d53c630f6ea54f74e226dceafff8095562f5e6ed8b889516df1c175cffdc5c04995e225427c7d58b6c043817557d3f5d1126a83530e2d8c7,0xa8279f88ad053fded89ffe88a70bb4097930e0d86c72a4d280877349752f429ca3f80b10]) (by decide+kernel)
def stopd7_48:=stops 32 [0x29fc29f57f009fbfb8c5fc42ee997f7f72cbf923dc2d5427f148410320e5f4027a910620844c8510b212451793e852860a53d85d91fdf7c3050294521e0ff384c228ffb]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 435 1110 [0x40233fe33fa33f633f233ee33ea287d7fee433e633e235c0e31c167867bc67b434e503f6e67ac67a46b870f7d3e6f6f94483cf6009505d72303044c7785313f15cce58ce38ca48c81890647db87d8bc094ff394c848cf28d99e34832018b7733ce2fc1f6ab7cdca5fa7d3cfe9f6ccf283014e13df338ae0244ca99fd430d8bdb,0x14cf6803e093c3482347e34661272802b407347a0030834763472346e1346a346629a1513f3c3e68c5ef33fa345e0eef9a150bff290179a2d1a2b1a2901cd138d128d118d0d8419786884687c1a1d1a151a1b080ad07cd0cbde67d4685c1c5e68540ef84710d098d088d078d068386f8682c68245340e29c39381f340a134063,0xf7c6d9a5b1af1c288008933c76ce03ae695c694458f9a491a3b1a211a0b19ef6bca0dbabcd288d2c84cfab3fd78695d6e691c6904689c1441578695421edf00f9a530869451f34a2349a0e2691467f45349e3472343e00126a79a4d11fb73486347e344a34120d25a9c3fff2af89a491a471a451a4309a371a351a231a1d1a07,0xae12e46202452f2ff86ef8e0bc56082c0ce70a69e4698420ac9e1a851a8309a8107f94f3cd3fa9cd358d3e9df34f617fe5207cf34f2778ef8db05e69dc69d469cc01e06202452f0056837788bc4d3889ca269bc69b469ac69a4699c69954fef9a636bff722ce6b9a613bc34be34ba]) (by decide+kernel)
def stopd7_49:=stops 32 [0x166126868f9ec320817b57ea0c0a21642442f6a11f17f7df14bf8657c72fe004c53fa811fd220857ca10989240a41cbf884243a6bbaf080a420819072fe62a16a9fb816a67eff]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 291 3395 [0x168b07060564f07d80651078207ec03095a5b616a0755716202452f11a83512e66e2e31f1dca81d4172696aeca6d1d99cc43296392f2d4100f19eae27c8cb58e4be3e8d2a7d9a2c0ea36dd975b5248541a788d458643a236d8ec32fe8390c6d4562d032f3b388dc6882b278545880cb73c0d5c2713e22f104457abbc43178db,0x1afcf987011264a6debb3d93906a0850eaed161361b1c4e9f52aad166be01880914bca6c8c0c4048a5e56bfa96a2b0ea0d4174c3a8b0a87e5fdb175752d45879fdb0ede4d7728abf516edae7faf16afdb8e6bc0c581bd3cbaf29ce075]) (by decide+kernel)
def stopd7_50:=stops 32 [0x3c4b37b0a34b09512e27f20c0cdbc033f28ddcb2ef24266cf629839b78067efe77fb926de236a19f862a0aca7e42cd2fe51b79634ddc5c5423f8a6066f6019da460c6086266868ffb]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 243 3028 [0xc22d4ef00f0d7295dbb39add07116605ca1133d610a535c6b7670e4eaf9c9717b66684028422c4ae07946acc14d5a84cf495f381955b8665cc1c39ae101313b0a04c4ed9cc89839adf0b38b7e6b74644d6c3e7e024d5e7579fd3ea6b5c6b4c021adb093c35b28f2bceac030aa6b5c2faabe70f19ad51ad34bcd68add55f3bbf5,0x636c7f33e24cd808463bd9aff190100dd1afd08c507e6addecd74b9d593c4618d7d803c0e04c4ec6331ce118235f202627780786bb40224cf7786b8c22ec6bdc0ff4648467bc26bd402856e647c1cd74b5c45c8d7999dbf323a33da080e35ca35e235de35da06e6116e035be026235d606e60262b7050231e60e101c6ba46b9,0x1ce6c146c0dae02e46c04233cef03542a74c28bdb2cb82334ae097c2696c67cc6f6ca5ff3aff2f6c5c46595cb2e5b3572289b80dd08c902a7]) (by decide+kernel)
def stopd7_51:=stops 32 [0x1fbddff58f7a63430fbbb4396991fc830336f00519fbefbbfd6146be19ebfbefbbfcc146be30a6904c6511fc530736f00cfdfee51b7e62ccfdf7ddfec8b35f0db5fdf7ddfe80b35f22d34ff]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 388 3322 [0x237c039c6c559f360a01fa280db339a6d54013a9c2446e95d9cd35aa4eaf9f3e08bdb97362636123622361e35f2359a0052846d8027a006a80668361a161b034d234baa867d7f3616361211b25701aa2fc0d5e8b9f34cea88d700cd1b07009d1af91b0300a51409e99cd32aa67e6f911aa57ce027403744b8bdb09720ea25b97,0x1ac11bfd4dc3bff76319b1f077feec5355d0e1b211b1f12536c4768d8597f0826a953e23ac6c246bfc10ed52fc4749bf362e362239c9eacd8e99cd30aa20f389aeb3b05120e1b11ce3636361e35ce77807823946c546c1c73eb81291b19339a6f5441e7362e359e007e8471801b601ce010c586c0d2faa002742384036c0512a,0x6559ba23e46bdc6cad5f9ac37b11ee3662364e366a010d9b331b2b06cc46c6c6b8518043c23d400b701813f0029c14d9785dc6a26ffc365a3656032a11e6016e0c7fe6a9414d53aa98735c2dfdd8c66c856f4f1efe0284f3a6ca426c9c6c94460223c400bd77e2028c50d9184ffe22c6a4ffbf9ceae5ed8b88ef2b80a31abf0,0x369a369603a612020310f006ea5c00e9806e847f8113831b66ea074c6d24065423f40b1423ecae19b3754b66d1c6d14061b4300651465cd8dff36823672366e367e367a040919df03bfe6cec6ce56cd9b839b2d46]) (by decide+kernel)
def stopd7_52:=stops 32 [0xff748d7c2cc633f84910bf88b9a187deda1cd189fde087bcf2fef043dee13f9060e6befb700cfd21f7106861f5f7040f9a3f8a6066be019fbfdc435f0cb57e99235f7ef7bfa6b468fef]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 356 1153 [0x22acbed894db38a9b5555ffdf5219b471a21266d946d4d5c5a43368a343e4cdac8da6b9f536c60c566d0468759b49b61555ca26cfc686c6d7c6d746d5d577c786cf414da88da4b229a9b5b065ff36763432369eadb7781b3918249b591b4f1b5754d998da980e383dbc9b36aa36a6c0e7b792bff761870de0726d446d3d501ba,0xa10bf9b7d555c4a624050adc07a8c9d83c66e146ded557fd6459a751a271be7ccc88dc18dc08dbcabd748666546a5c69cc6894986db5cf36fe36fa36f636f2135a60d9a6a1b7767d2086d9c2143552161ff344635ebe1b751b731b6d54db884db48559463cadb578e226226dbc6db5557012d9b6b04e212f1ebe6da4535a201,0xf491b66cd3e8d178dcd827e7f38bc0658dcc8dcb8372a372636d60196033722e792f28cb9b28bc0658371e28653ba9371a36d61780cb1b751b6f1b5f54dc18d898dc586ba902420581a2d2fe026e252e6dbc6dfd501425710dc28dc1ab995feb9f25c5ed812100e31ac51aab1a991a771a2b17c25ed9b7354c4a429b8701a290,0x24e4ae1a330944db0849b9de1b5d1b931449a95d9cd3f8d188a73f3fba9371adfc6d8bdbfc926c3cbdb171266ebe7]) (by decide+kernel)
def stopd7_53:=stops 32 [0x23d031cd20554823fe067e29778620d7e72782fe1aa69bd84b8ff7f78660a5be38836f0894dc6902f2391fc53083032800e347c940fc830735f00919f8a7a7234950a1fc530335f7db803430fbf]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 339 3530 [0x8e013a075e0cef92b653128ad7cdd38a20825b869dc874f9c073a5ed8b89430265071c295d29fb00ca25cb1c00c28e1ba50941029d0645495f36fb8d77a9ba3093f2b80f10915257c9befe35374a37461bfd00372127a0dd081628043161b2be4271bfe6e7daf94e9b9b73c0dc8da53a24ec6e74ce73c8e92c249eff9ce4f575,0xdf2cc83ffa2986e4db0e6efc6e94254c6f0c6f04149eacdd7bb74a89d60be729bbf7b44a88dd68a99d676c9bbd1ba373ab27894f1bab470a554eb21d37763772129a37523ae4ab9d66edc6ed46ecc6ec46ebc6eb46eac6ea5ce1ba71ba11b9d11e94e9beb2ebeecfed3e805ed83b1c27894b2b129299d06320cac94cd74f0912,0xce03454f12ca8e14a39d6ac357025e12c6b6ae194926e204bd6e0b9c1e3b672c896173f7eef34763cf6093baaf9c06e84af816b99c11086dd7e52cf380d153c40310594f4d5e6f1c2564ae18529a53378ab70cdf90e9812f16dbb0cdc90e9812f5b861d3b66eec255caf9c04e89717b60ffc521e4a790c2a40508ddca9744aa9,0xde595f3e7c0ca84b481e399c8590ca64a2912ce77c783ecde48394e59b7]) (by decide+kernel)
def stopd7_54:=stops 32 [0x641cbfd44a54389aa7e8b6179c7f448013f188210a109aa84ee290820641cbe804f5220c4108990a2164248a02553e84ca3c2fe25e69bdfc1fefcf7f78a3440fdf]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 442 3302 [0x46f7c14d72dcb0dee837b636465287e233c02d68f231bf1e70dec8deb82c7049797ef86f0caf9c4ba820599cd4886dd7e69646f54ffd7f378212e677894d578d96cd4f85337a6cff5e537a20e38e7faf1081e377e12da360237aa37a601918de88de58d718de78de680978de484b595c334ae371378e0646025eb70c3a66f155,0x42fc2357ca705c7054704c704450e02837ee8f29cd87381f006389e1c0f1c0d1c0314012a01478a1b233816003083812380e380a0e01a39cf1e702919c0102f37fe9606cdfe88cdfd8dfc8dfb8df88497a7e0283470dfa8df98df88015a1e702919bef04b77e38202e901bed1beb1be91be7461be4b8471c28f386f946f8c6f8,0x8519e0781e4b0e168e15a381cb1f720a466cdc670a4709c01e0608116c27e21e1c251c23471cafe3c384208cd9c1f1c1b14e0b8e048dfa84f8066d6f0aed5e706c14de7e066c1c1f01c151c0f1bfb1403782abc4d94b7c978c39ce0e8438368f9c1b1c19462704c14e6ce038df9863f0016aa79c1911f76704470346fe41ba70,0x577ab94a145861c2b4b1d8670bd1c384e3681e0cb679ce0887822026481e4b0e18bd8fbb15581ab8c64e6c5c4110a17cb6270bc2026e27e81e0cb67]) (by decide+kernel)
def stopd7_55:=stops 32 [0xcfe3345fa488d5018a9f9a27f20afa24fc62be510b21245020a8bd2020e8297f208fbe397f448002ad3f35f1fc622657ca10559240a41cbf88218d28bb98580a213520ff]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 295 3604 [0xd880d153cbce503158712c1c4707b1f92e738928f3d892e21e0818711ccfec7e3849712336218b23963f146e3f6711409c430d39c41070fccf29fedde3e1ebc7e18e1e81ffe4d7386e29c3b3b0e19a329c390fc111870dc6c432941f7e4fca070e1a85881f91ab85f2329c334707de93f8f9c310670b51c196ec31758e14679b,0xde59c5b43924b779ae202fd1826b8331002e50a8e94288ae0795af29b46a9ebb043389a1fc0e081c66dd86e394f12728815b01dbc1059658fcf11819b38b22825bc338ae04e2a8cfd338a60e288a9e7f6f0cd89c4f6be5ce2680a17c8c0c414c4fc1038e9e23f351d3cdc2389183f889f76712c712470bc6c232fca9f1f96031,3]) (by decide+kernel)
def stopd7_56:=stops 32 [0x1e4fe41839afa267efb700cfd22f71014ed0fbdb82085d1fc530335f1099bbd66888ba1fc536f00519fbefac5fdf7cc2fefbec97f7df4081469612a25c4fe29838f7926888fbf]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 341 3630 [0xbd3b101462951285fa2c3fd2fff7bd27f8ce77654a1d5c051b5e08d2329febde9b993223f4c00db3380862c013a7dd096036d1c295ff6a64c947e88027a006a99ca8b33efba12cddb5701aa4681b4a6dff5df4e987b6f8cab825f2b6074dcd959a3ce05256c3abbfb226e0a9c1fb42f360f53cfe349971fc878d659e12f5e395,0x9af91ba1ff062e055d51a26e3c5714ed88d4dfbccf33653bb09ca25f1b614a0efc3f640229fd4d83f5c0c741c0ea71c3f3505c60e1c981d4cffd55ca0d81d03cb044e0e3d901ba83d5606ce00950db2a3f552d9baf8e299975028834daacdc79501280b702ec0c6aee5014e7dd138c016e0c8c9f44dd3dff53a936a081c7ff80,0xfdf012100e32ff23a5f362f6e53926ab81373b45b2ec9e9b9ba9347ee80e18376aeeaaeb2ec9ea62ae1a26c113fe54379934d99018b87edaa08cd110c5]) (by decide+kernel)
def stopd7_57:=stops 32 [0x5106de18e9ff033b2bf0c29b7ce2ff89a37d1a71fe18736fdc5fc530334447c2dd00a6106065001cd0f81ba0fc830735f44c00919ff26888be1fc530335f00cdd20c6ef091fbe23443857f]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 335 2032 [0x529ff0139d5cb0e0994197e91c0b267265ec7f5804a8115852d8025431c392e1fd2053a0ddce168e049330ea8ce468e4a95c0788c3b859c2b1c071bc6725c72546b5c03f9c724ccf1c0c388e1673ce02a585670ff9b571138061289c734791850372ce48829c8f1b03cb1fca039e028a3012380235aaa8510c4b7858e20b832c,0x80d9c5d0ab2781428833bb004c8e7026a392e1fe6394a382ed66ce55bdd598811c891ca302ce0ab5ab360510e548e4a95fb9ca118871c136b390e0e5384d8ff11c9f09c4b02d59c116b394a39463942393e39363926390a390638de38b6362b35b607f7814bb9c18c8381e4ca271d43fb40ebc2703499b29c99021c9d008726c,0x15c416707c994e589df1e0fb06c6f73966383ad6ac357e702b6b7802acaf37b7ab86706c9db77853fbe776027bdbcb6c4125b3f579b9cb35be30ca0ebf3f4d5eece5883ab8614e0c93394e779ae1b387614ede056c72bc4f01a2576f1f6cf4f395a395e395a0e4e8e45]) (by decide+kernel)
def stopd7_58:=stops 32 [0x409ba3478a8be287828bde8510b2122137509fc016e6825177a8d0bda0410309fa5458704fc8dd0f0434786bfbdb804fc62fe51772c7fbfb89fa843c2ffd1a37d1e714ff]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 304 2042 [0xcd06529cbd6b80b90732cef11397ef7c5305819ae72ec200224cf0432bb398a2820305ef9ae73243ef8732c273241ac9e0731c731407304272d41ac9e01bbc05339861019e37c0cf7e382e1cc12b11397ef7c53397a39766fce5c83a7d7396e0182f7dbf396a01d78ce558ddb77942b0270f429881c7c0cda9f523e9c74f0126,0xfae218737ccf4f5ca73951f82e022414e72958627be4e14e033c19ce37be73844fae2189cdf02cf4e394e4f1f82e0808914e5d95866f81c63c27c70a1be735c1cdd1cdb0633ce6c8593bb00c9fe300f0df2806539ae39ae00f19e52950f01cd503bc4a7f85861cd32602500c9fe30df04e638e61a9ce5e805c80e688a1ccf09c,0xd98eb14e758e748a073842033c015c0624fe511037c39ce006784a738c739c4]) (by decide+kernel)
def stopd7_59:=stops 32 [0x67e51bb963de4820c4ccfbdb848d0d1fc033f7fb926de236a19f8aca7e4fe51b7966ee356a020cfbdb478ea11fca2a9120833e1008f6013f188210b21240c951e3168d2428c5a082fe00bf13718ff]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 201 3702 [0x31ca808933cbafcecba155b9aded5bfe75bd0a6d56192f5174ca6c44a5ab7fcf6ca13874edfd410182f7c5bfa945a2ea2d4c5c031cc42799e79953018e13c0c41158c70459b558750f1d3ed630e8743620ac30687011200112d72ab4f3f28ab0eb1c705887ae15231011267846261ca14429ca1c78ac9e2c479e1bc9351cc5d3,0x39c068894aac9e2d18e501126795069340448410c10678]) (by decide+kernel)
def stopd7_60:=stops 32 [0x18635f8491020d1a4bd1883c8e13f90308083187d7dc10cd68fe019fac28d7c33d7f7df6ff98083287d7da345288fe019fbfdca36fcccfd9166be1b6bfbefb7fd0041963ebed12f964584a8106ff]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 218 3727 [0x426955a32e8efe5669bfd73efcb52357d11621bff7e07dfd7ffa62ebba21efe4d2a015dffc5cfe2d0ca1400678df8e08e652b8eb7e18b413693d5a371bcd049a0ab75f59380e7079f059a03f49ab0f3f5174ea03341b39d4fd05bf73e0294536033550c14680a567f3b6eb9b293430a080b96b8d7386eb80b90d43572e55317,0x1d77fdfd676383e5317973df55f53f56f5317e79555d8c3019617893f3c305e98353f56f57fcf86fc745d32cbc6bba6e2d90142a879f28512cbc0c123a9b25e985]) (by decide+kernel)
def stopd7_61:=stops 32 [0x33f287de9128c7cfafdff17f0b75bc5251489283eeeb4e3f8a420819072fa013d48831042264288590922810f42971f423d031c20d1a4bf2fe18835f9c9e020d1c0c6c2ff]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 375 2687 [0x5a1e70281ceb1a5bbe01c4ea8a328758498757c050df00f2f5c79c4eae8ead8a14d73ab296208262c0e0755c33cea78ea6a3c0e37e3ce22c197ef821d550c6754c6ff650ea8a33a9e3a9a1279d4b00d304b170272561e7ce6a80a8780400378310a31e276f8c61ca53a922943efc04561db9739a60a86b03104a78c7044e9e51,0xb3aee105027675dc75d475cc1d7101fdce926c4328acafc285100f0381d6f075551fd6222c473f12da603ec4b7caae208b296f92e1c39c0a26071620f5c06f4f8e5beb3ace059403abfce175943ada3aca8e145807cea989e09fb0483c10eb78eb6804bcf39d5c0e75ac0bc092a96209d6901c3ace3aca04a9f92f378e262c01,0x3b0a0a1d8314aafdc77876051888ef3dcebf8ebe8531675ec57e75e52c4eb9adfcf2e7293aee1afc380b25c23365a79739c9]) (by decide+kernel)
def stopd7_62:=stops 32 [0x40c0a77f8816e992a4c2d152ac8f89fd13005267e2928302517768a3ca25488fee9614536a460a1f2fbf7fc5fdfbc2dd3fd22858fbba308fec8a92057cd1c3440e9f102dcbfd22488fbf]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 367 3779 [0x715d727b7f39355b9febc3f97515a207e6c65902513ebbbe726b343f0f182893b03834a740d9c562c294e4bd4286f96408c6c3006d85e609becb20423600d5004f4ae099e60b04c765901f1ba680d64144153805887e2e01e3bc03105a8da715b6d1703a21bea0c9c40741f951a0c9cad0176dd7e7f1e0b8c3c7059528ab27d4,0x848b8ca18227545e5739afe82e9bb6da202083511a0bb46a1446894a210a40d496816395f951205eafd5b2d2d34a9b0762ffc43568e62ca507b6205a011afc436c3441280b716e31afca002dc35231a874e3b827e89902b00a70ef2b195014e1100518017a572dd48f31608cfe8fa6e40a5ffc77958ca944b9cb56c725c65902,0x1510c4a0c7081893f176fe706934316b2323be18b77ce6d8f2d91dff606001942d230463c0ddd403a6c]) (by decide+kernel)
def stopd7_63:=stops 32 [0x12387c20016e8fc520e5fd12004a9b2149a994fea5c23180a41c3028bf20b5c3e205ba44a950f8816e9fc535f01499b8a48c4ef092221e2a4e11f102dd3f8e6be0292b710292f7]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 393 3814 [0x861b49c5eef9c58350f180a7419b5ddf775f4da952a0b0d6f3b2c81e99ca352cb207610c069b102ca766bc11752874c5c0a280e7b5e2be2c5df531701c60242069b4bef3a40dcaf9af162e980f53b168ebc5cb6db187206acd5b51d7944ac7516219b65d5f01038657ea1a3536fdac73300f35b5efb20663ff52a26e27e1403c,0x10c74a51d9406392c18e0b110e7004c8c3c96738ac83c180f25802640065387832c39c282add818b08e581b38ac58529c9741d0a1be590411b778f864d36d41287e1df27abb0d5f8c9a143b5412bf09cb6e1405b817188857f1c7782c3cce74e7410df5081f83f0a208214a31c100c8ea2c44ddf166d0c5e4f6fe7164be7fafa,0xa14aacb696ea1ebee940c482381648bce25bf1a5fa501e0882284161894e4fce4fa83c100f38063bc697e8b0a71e7208606c2029bea3cf8d0c18eb5e12c]) (by decide+kernel)
def stopd7_64:=stops 32 [0xc4105329dd224be1a3a34692890ebf90ffc4fa16ebf68d336afe5867e85b8a4a9d0a4f13fbf7fc5fc2dd37d21440f97dfbfe1fefde182dd1f13f86a438faf9fc852dc9ffe205ba052a90e447c2c53f]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 327 3779 [0xf10dd9b73187d79e070b08fcf048f068df9ede53c1297d7e7e6e412c14f4c4f8b361b9e0b47fceec4fc61cdc82493579e090b15f4c3761e091e07261cb7899f81ebca08963c77850a1d830efd9305815b1ce0651614b6f02b600c0588528213bb010e1e7d678151f010e576f2dcf019d9e051e030b0ee0ab1c5767e70132564f,0xb3c323c2a27b7f39d9701fe7faf0f078f06ade7804767ced35e216df3f0f0b8a785401e5af09cf089df39d951e130b0a1e328062c639189443780dbc07e0b0a01c1b783c161b795d9dff1d9b078454e2be01394602c51a71f16afc625f80870605104d5f1de14287e0c3bfa4c07f36e4f07bd85f89b726e41341d32fc0638f07,0x6985e5b116787d1c2880914bc1b7f389e1d01e17334f0ea9c1ac85e7faf05818214ece8442268afc3c363b669729da109e190844d0]) (by decide+kernel)
def stopd7_65:=stops 32 [0x82fefde19072fe013f48831041052a646888517f5122d0f257f7ef288597f7ef24414aa1029072fe20a6d77aa7154a0290714ca5518aa109162a7c7f00532bf]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 324 3855 [0xae2b98b67c345e1a0033c6fe6352eb80a7d982cfb622c4b5269bf988008933e3851ac780224cf560a7c6f9ef8c7c377a83c4c82e2d27abb0cbf38a9a8862506392f272805705016e05c621be5058601e33d3e18146d963ca88318057002dc32e050df3deb88621411d71044100c588008933c11d88b0a20305ef90782c41593c,0x68b8f0de9e0a7d6f00ca0d4fdb8e1bd3ca8b4d5f1043053e16506ab61b4d0a7d697da63a0a7d1e2b278b0ca500c28e08862ea5e7829f544b989f17b69fa8196a4bc3166d1560a7d454b0ee63bf9db44067802b8016e0a2206f9516979a033c436a1bf527d71053e96a7d9f6c5945a00224cfa93d6daac14f8df0f7c6a5019e00,0x606f6fabf1c10]) (by decide+kernel)
def stopd7_66:=stops 32 [0x3050274fafb46963fca166eec91004eabf55a1fc02bf2450274fbbb47963fc92809d3eef5561fca3096809d3e7b208fde19052fe013f48831042265fca2de597f7ef24420f5528d337883a7f0a520ef]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 261 3888 [0x2f7cb794c5ea25bc91896fab80db8c4135e05a782bd09af8c37a7c79fd3ed820af40b0ca0d46b361a14e5057a0564f10c0308040c5d79e0af5506a1edd4581d4bf97862d582bd563452477c6a146dc4171c67c62fae02bd136acfb60b2d6310112678b8c004499f1eb80af59b3ed82c432702c60224cf046367fbb7d5c57c171,0xe349d049a15019e00ae0a02dc0d16029c2504df2c70a1bf988b4401fa01cec6a5e8809d02200a500cd034d4dd1cf82202e4214d70a2144638ac9e0d11b6a7e96355d282c328d4a2d011267820224cfa8df89be0b018]) (by decide+kernel)
def stopd7_67:=stops 32 [0x1642438e9dc82065f4027a310421442c849140a8a2ff8faf13fbf3c5106030e6bfb93f8a6be019ba418d5e124443c8e13f8e6be004337b49593f8028cfdd2c28c3013adf]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 346 3866 [0xcf2f8bcac85340cf419dd3e0c70435879d47975cff60a60f2c05137173cb28ca9f13172fc4f89e731e570afe02946e27ca5f80a111953e7a0c197f6dc68221639af5f0f368f29828c7133ca28e7d9105d33ee51f44f358f278a279a478fc0827a04013f08043c22eea062ee3ff05c678f43ff3cfe0a06fdf9497233c76a94dfc,0x30e09bb7c1100e2bc30a7367a6d1e274f0a31e14d86b2781e9b05102979e0182073d32360bd3013d2e10e7a5401889fa601e094a2019e931e91070df00e6b886214f478f46829ae272c3d1610cd81c45319e7a1d1e071bf8e067a2414125e5fbe06fd614259e87462e1bcb699793909682012f478514c0978f42a32a7c33d0a8,0x8e59067470304d866c12304099a03f0b713d2a2df0]) (by decide+kernel)
def stopd7_68:=stops 32 [0x196a1a6a7e417f448013f1882025d1a28343cd448d42c75fdfbca2165fdfbc92283fc25c93d3e804dc9148aef5661194082061c74ab10b5212345578fe893f7b70038ebf]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 414 2100 [0x23d5e970a7821075567767abd4f0ebf0381f3d5a2df043d563d5229ea71ea51ea309d3c100c2a738609ea1119e9f150fc9c6dede4fe0831d7f1cb782c304379e9d150fc58606c1de50a2c3258095593fc657e54428087050a0b832c0a2b058866c04a21bc066603f15bb01294040c8e5a87832f5f0a163c29b1d7539e3f8792c,0xe53c33d8e2bf673db63db2273d52030f6183fa7a61d3c5de6e9cf6aa5c049a9e0ccc339ed714f6a8f5ba9e57e53d4e3da63da23d9e3d9a284751ea557e7b2c7b24181f9eb11b1767ac45384755433d8e36ce1ec513ebd3c329ec3050fe9e9867b047afd1c3d7a3d763d62afcf5c8f5b843d6a3d66083a3d460fc5df1ca7273d6,0xca7673da63d82103e7ab5aebcf4f29ef10ae061edb3bcf6b8f778f688f5f80068a9e576261ca0b28614e53d9e3d7a001a23dda3dd6a794f748f738a79429ca7b347aec21bcf55b5d79c5729edd145e219abf1d4309ee51ee353d31573a8e356629ee11edf16387b747b1422120457e08ac0c49fc110afc10779ed907ae412054,0xb1]) (by decide+kernel)
def stopd7_69:=stops 32 [0x18d050fafb439e3fca166eefbe83422d58584a89fd130033f28ddc5dd7d928da0fbeb45263fc9286effb422338fe890027e31042fe516f2cbfbf79240c4212c068d3389fe21279efd]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 346 3961 [0x1fd2c3136806f053c4b4e0224e006f01bb0761351a144a71020fae7d6026f76850dc5eec3a83dfc874ea21f7924620eea4e070303f8cd85127d776189b43f0e987989b02c6543f084e2686c038427107b006ee381d35784e6d76196a1f943a60b10cdc72310fc1c98286f03f03f0a01c1c98d6eea5ac728515e569e3b7d301ee,0x69d5d77f27f05a18835f8c78eca35fe64d2878eaed084299ebcd53d87d09653ca73f13a2420cce0213818505c19645e9b89f72181495b173ea44dcdab279344b6d59d8e2bf7368971ab7b1c65d18ca54ddb175fd0a2e9a34f7c6b0ebae95cc1582c30a57e042041f8335009bea021f880cd550aace834389f52ffaceac4afea4,0x5dd2c61fff5699a359a03d1108757e21d]) (by decide+kernel)
def stopd7_70:=stops 32 [0x11b4fc3153f102a1244bf9250ddc52d3f0c54fc3569fd4247a7d0c7d08361208ffd95f8620d7e717fc5a17e864bf47f20a44afc30c6bf092221e4705fc82dfd0895f884bd47f44c00cfd6146be19ebfbef98d0ff]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 248 3912 [0x587537ffe7ccc99f33030f0b9ee501bdb21cddb17e2a4ab929f051ee3548468f818f70aa5f362e994f3c3496d9b21163dbe037c643c61d4dcdf3c4295d9ecf089f2d14f9283e023d9a044f958a7c8c07b2c58fff94f8e82c7ffcad93e623e5e3e5a3e560f948187884485d94f9388cf638458953ff830f01ab2a62e544eff537,0x40f1bf130296ce0b0337ce097f4785296c4be810336221f3b067ce41ef81311f3d007059f3b478202237e025ec0cf1c4f9b84bca385110459f391bf7cf9a84bb80e37e3ce1f371f350597efc707d94bac03795e6e1e3294fec357ffc04d64f4edf579b8601bc0b2df4d5f6fee9eac03795fed9d]) (by decide+kernel)
def stopd7_71:=stops 32 [0x24a1bb8a5862a3f7df14bf861594bee1052fe411f7c72fe890027e492add2ad53f9250ddc52d046ff23f0c59a8befcf58dbcc34f0e760a6de4943670c54fc513fbefac5fcc25f1459424a0814ff7]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 275 3999 [0x362d5968b00794426c261c546a665b7529b16d48f8c650d8ab21321130a5710476064654d8b6fc0f2884b84c182a02c230f1c105881c60d0a5f608cfe23b1a813114a41e0804c51e1441126822d1105bb8d380b73b0440eaef19488ffc053884aa30e2c405b88ea5a909302202f4ec014601626ffffc230e424550e16a1c0988,0x158c85389c4c699c8f8b8c40dab017289064111621c7726d631642941c9ca1ebd3f1f4cda02050e4fe4622c0e321460a42851d40a50e24639bb168631871a909f018bb286c55909d144c495ca079450a00f51528184e24d03ca]) (by decide+kernel)
def stopd7_72:=stops 32 [0x12274d98266c2df614eb05ddbbc65ea4ae283e34d882eebbc9466da1469713f8a60e6de898019ba460824a0fbbb849b27f784a333e8a67e4852d8dc52bf11b24a0f8dc82be893f2418aff]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 300 4020 [0x8f2dc16028baadc68511bf9627e19050221d21621326668c798ad29ddf5179bb2a07ad9918059c4a326fda92d1a2a022166215e2899102b331750c6302ce10ddb1ce311a1985438053437e21f21a4fa0c73dfb7a82ef2a10ad0750e398101d1e5bc7c855aa1c5d90ee721488781ca318702fb63890a9144c7a03c288252d4a14,0x7acef3cc66bb69b6d9c67fd9c6eb485b80b384ccb305dd63d76d3b03b384c8ec9e807cc02ce16f587440f5ce6c9760a0401eaec1408dd4395036607a813147038e601310543b369a0bbc419caa84944ca829ddf5ccb52a6ea16a1b2682363998563950ac7951de3b8d43963054e43d2a0e90b53b937da02d136887146db4080e,0]) (by decide+kernel)
def stopd7_73:=stops 32 [0x24ab124e32890d0a7d78a11c504216293fbae829be863a85dc9547fc4bebfbee1fea110a3e15e8052800e507c21b07e394243ebe5760793f8e6be004283e6e61a1fc28d9619519718298189283e3677]
set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 332 4078 [0x719c41d78a43140d0a2ac9cad39186cb6cb47886184d081adba0484038cee2430420877716b7e881c3149a42fc54a9427174e0c2cdf9af9ff0185885e84cf8a90bb144ce8a71564e25fa70d96d92e96a1c9741409db2ed497730391e936a1c1409dd45a070cc1e7d2ee53f95ae6829e064217213362807acef3cf3123cf302ce,0x4c0c4c26a55bb67b19787486b80c86aa30683135bc3469c6381dfe9ae1c3df8f861c0c7ab1c171878caf4868bd89a7018ac9fc031e0a1b2db8f038df887c0a50f7e381d694900dba30e3b76bbea10cf0b6b6ece151652a078df9b775219a134a46bb94865ab9b346a2d0ecf4401ea2192a96a221e08431c4e268c5059502261d,0x1981bb000a903bca02a599b99e64dd72a0d37f371d8bdcc19e02fc02ed778bb97eb1c762510f6f4128859b5daefc3a57a14f4ac97db01bb643]) (by decide+kernel)
def stopd7_74:=stops 32 [0x308a307924fe290820641cbe804f5220c410899028d1e12b0ca88eae3053083032890e6164fa898019e8c6266fa517abfb491663c24266c29d8cfd]
set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 411 4127 [0x2d968bb4395e97e853939bef0e87b8ba3ea5e820984a7a26ac501d637d4f3c6a7506a202a59fba8ef0b5cca81bb0fbcc9b54f303881f1cf304d78e00bf54b58e5b80b3ccc2837674f709e04ba152bbea202fcef2b1c121d19e072a43a22cf0385f78e605351e0880bf7b440fe7ee16382cf017e0479a0cf1017eccd710044bdc,0xdb9b55b8d49d10a500eaf973cca23496c785100f824f33368894281eda006115ccac739e21f0281f5a22f1005f8186cb6a07ae624d019795cc015a10f8140f6d8e3bf0df689aae809855117f70054836db4bf4cf44bd4fd01d655d135a077882b4393945e7b8b803ac14dc13080f86f0075b366eb6a7b808ba600a928ec71de2,0x154c5c4a07e31c77881f8ba852db17169b455b6d27d51d27644ede16dd5e6d0a39f80a96608d76f3400de10aaf0e08dbe01fa880d8fd41a1c4da0518690ec713a7d48f]) (by decide+kernel)
def stopd7_75:=stops 32 [0x64bfbefa02480a34b09512e17f44c00afc4cca37749b44993fc9250a7db09717f1332df4f6c269572bfa4fafac1a892e491608a76e27f2493a9f428d2c2544b89fc033f28bdc9166de53a2eefb]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 258 4189 [0x4a1f80bf0cf00b5a38ae097d9d48b4dd1a0a9c19b49a9802242509660686ca687e02e9c3adb17040ca6e2f99ae0718e0b3c13789d28882ca4bb3538bd3726e6541df1ca62da9536072b3c004480139803c4cb517b66d37135ab6061f884af2fe07341fd6d8b9b96c13682c3f4c4d5802ba9cdab2784636c46dd4d7a88008933c,0x8785122746757468bcd1a0da881bcfde925f750bb37a4364271466352affaefa74c0d7867cbd6ab825f0b4da6e1b6788052400897babe344dd9e6c1538312682d9e8d4c96cf8e54b2fdd9e2b1d9633751678a723a20352e126789bc8ed4a9b039]) (by decide+kernel)
def stopd7_76:=stops 32 [0xd0e8a5a4ac5fec32e3053033777ebac6eefd730c0e75120af6ef612e17f44c00cdc6313146eefbeb17f7df303fc95c6de146970bf8a60e6defe728597b9264df]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 237 1251 [0xc3ba0f90191a0f50029c2ffc39d98e679220f70860283d43cec8ef107985a0f120eb119ffcdfc28b618e01a3473749077c7042a0ef20ed083ac22068c812c5f7820df53a6808dae061c521bae424341ba050708b2e5340ca044a206320db14c3c0e093bb41d241c62c6059c080fb47031683a483a431c013a3681848124436d5,0x2105210310df144e581016e41f216510376c1026a381a10101c43c40e601286319ff50bb0b41c9ff708201e67924683fc20ff147788807883fc6e924683f40ec507f85d8a0fd01314626d07d907b86382541de20f1dc7107d828015d1ca9e50789076841ea2bb18dd883a]) (by decide+kernel)
def stopd7_77:=stops 32 [0x3180121c7c7f60841839235f7ef14f3fdfbc9724fe146951029819af8056e4920c3eeed0dca42225113fd8211712fbf79e5fdfbdc27f20c1cd7c008247c6f51029819af882498ff7]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 303 4165 [0x1092803c79ad0424242268e1b8814442460508f8458071c4c5717f86c7108b90728ffd1071e4242423e423a422e3ff65a0e3c21e0b00508a2eaa041b02d088803841b01a11d210f57da11b08464845c84545421afdd4ea1411089858188444843c84344e1ff35f0ac701af81dd085908083d884149d4142124206afb288841d5,0x84ec84242d3a9508c909ca3cf641e807f71c10403cf60b0caef1014272238db44f71e0851094842461771dd09ba386e527f424e1426a77a884c4845484cc57d884bc51109b85d386213521330206f9e55274872813a205de04256424a2951420e05df3fa0f30684c484bc206ed969106f425a21c6139e0425612741094909381,0x284fd1c286213308d7d9509e8a843423aea1eca1508586beca2]) (by decide+kernel)
def stopd7_78:=stops 32 [0xf03786eef03624fd24146d7ec2fefbeeffa8d7dfde18c4870a3ebee1222232fe487103e6f0a34784ac32a23ab8c14c20c0ca243911f0f095865425c60a3002440fbf]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 314 4256 [0x1c0690eb7b13ae15c43271e79b10a25285f7efa5009095a009906c055943787b2ff15826d164e50a7159b21d2d627540a9d1cbafe76bae3f1e54b7f751046a14457fba8545ebb706818ea4e810e77b13a604be0430271566c638293befbf4a051588038c1b46680b39c371c565286f0f6050475f8ed59bae5f63c0ccf6677dd4,0xb5040442d0a4bf088a921e213becc4426fb104c581c6382cf0f7951a96a22bfd92ea643481931fe91e9503261ae608a55cc974b7732d7321de032613b60dd8ba97e02c41c347da949a064de7a16a9d6e883b51754c393530e53dda8b48c876bd89d92b8f030a25b3631ca91fbebd0b529be8866e1c5b1e6b0305886c9f]) (by decide+kernel)
def stopd7_79:=stops 32 [0x7df77fd8512b8d7e2254149fdd04c8a63a78297bb625d051f3ebc24146c75516fbfbc90a207d7dc2441d2411ff033b1267f597f784ac31b5c6be29778620b7de062538ff7]
set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 280 4290 [0xa834f741de0b49ebf43ab344052754f5675e7429c8c0ddbd2a4bf1887b818384f2b3018c8d9060e0fda363850c76842f177f7dbbe9c4044e10690d0786f78aff61822702e5a2bd3c6890f51b89e30144a47cfb0b5cc141d0ca57690f326278454a246484350266ce9ec31681fdd410697e8b039a8e042b0078577d442158bec1,0xa341c88a77b98b4dc51f41c8892912a4e97ea649c85fa9c7c4da1897ea7f5f1f2819309b87504364a490fd09ed140da06cd4fd302638500d7a3810cc27e862210cd50335c0e31c167954e3f50b513f474d92fca21f64c4f485d4776696a47c849908349aed013c8487c8dc4f384032610def65a484fb36a7cbbecf740e12ac51,0x2deb3e90ff089ef0b2]) (by decide+kernel)
def stopd7_80:=stops 32 [0xa60e6fa50b375cc9ebeeb25f5f750207888ea091e9a7d88957a9576bfbef851d84fe59287269fbf79e5fe72eeff61eebfbfd86cafe28a7ed4b097c3dd0364fb2428a9f5f7ea15cb0ff]
set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 384 4309 [0x2add17741a4d5697e9a22064c09bd58f55a01cd01bc79cf52a2c7a20ad50d12dab44dca05242ad97ee25b137a8ad5f35fda8b056a05b6c170372abf81cd54a6ed8b81b807c37abe6afa2ea7b808b881b92bb1c3710032610368b37640999015a843f11a2cde91001126782b4581c6382cf33193d16064d1c088e03054eae69d4,0xe31c01fa362c5c020e14428e33812b5458b4543c36029400af0a1f0208ce012b00e7c07cc63826c580a5002bc2874082cac7822089ae12cda066b81c6382cf01c88dea5129b37adb18e044f050bcd3337e68038cb3a2c39cda3b7581f0371581abc7009096f458b402928e2b0de06e00484028d17f9688817d77413701c6024,0xda8aeb963e4d56c353101cf80ccadcdacd96d5310f2a1c3e5a8ba8a8786f5e381f8e3380fb5458b4543c3603f401070a230ce00fb021bea569c]) (by decide+kernel)
def stopd7_81:=stops 32 [0x13f488215f2884ee831e9fcf35f28d5c63cb35f0cd4cc810f9e2fe29839af942cddc3353317e81922f942cddf327efbec97f7df403528fe1e251bb9eaafe54a593e866a7efbec97f7df401e2ff]
set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 354 4343 [0x90851481007d86715ea064a480935518e009d1b2e7c88f851380e2d26e741e6b8207e5d703c01fa01446971e14a288541e00a500a1f4b00f04d973e28740746d41a18b341d727d4c0e12ca3ce0b49aad76823ae2023d02cac7832e39aece08151d00274177b9088e8acb8f0a39b384d32545c67ebbc48446c565c70417537af5,0xc46836b7b4a192fdcc51880668da02745ba0cff202959f2a2dda04f42221e1b019a225a145e01aaa961b52b385af1326cbfc88958516889489cfb9d71024201c68681870839f17c224e1cc169b433bd054626e4030e224a26a34327649793dd049a56bb6aae04843bcc63826ca0334448c28ac035400e301d7318e6b9b19ba48,0x5007181a9528184e2d3694b1c566cb43c80d511370a3d0623489a89c51d86715caf97686cb9f00c3aa075570d973e44cc28e435cc6a0d46a2c451bb3e1ba8b3667c51a8898896d51aad21d28a53740c38a59225e1466c]) (by decide+kernel)
def stopd7_82:=stops 32 [0x195f449f8857ca27f0a36be51abd60966be19a9990f8a60e6be50b3770cd648fc520e0db4fe792a2be890023e5109dd2afd16b5063d5f3cbfbef8a5fc820647df1c7fa044bf]
set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 446 1311 [0xaf4a6a33aba25922570b41be44aa0379f44a644a2f464a451c893dfe4a24d1f34891431bd55cfee4599f366e080354013d2bc73d09034496166c73e224911411bd4045200c986757030e045216890c88fc1a23920db222f22471b0917fb01bcf913f113b7f535165ff3a489e8024203448a11218a31c1362033444e4355701aa,0x9089d5b8ca23520e31b0f18031513115316a33aba2732271226f1f870b44da445e141c60de7c57300222a2a8b380cd1ef9226b226904b28802942ae799c899c39f0401aa009e95c44ca44c63b1e3b1a058289852c8a78da25f02ce308a88806683673d4897409cbf002955cf8b2292ff64f4a512d83448a44827736162ffa228,0x710fd998fa65f22be761824d224f074cfba4a08a489ec89e4ee89dc83946c4c601c4574456c061d519d5c126811485a0df225501bcfa2852283018700354013d2b8061c0193224b0b45020da27f0e7c44fa22b237aa27b0b4486110f0d80cd1157563804f422791511f8511d913a8a1416897c6c446cc02801aa22aaaa277223,0x140a2116f229506837c878c9a293229f2209116d0a5f229d229b220720e922012299229700e7079f3a4a01fa4c06d8a8a542d14484c3c36039c45ac297422066c546cc0588b4852d88b3914991488a8a2c3ecca1e1265441222ca45120c126914790ef93440e451a001b60451611449de3b18e00e71b2ab22c614b222c2450e2,0x18036d1c286c404e8454a2917526299481e0845cc2298d1c294441245468e068a841b2809d169311710a610a2a1]) (by decide+kernel)
def stopd7_83:=stops 32 [0xd9bbbf3d636f30d3c39cb31b10530736f44c00cdd2304146eefbeeff58518e8c146be30a590d8a23f8a60e57e19a518dc53072bfcc50b1f1bf257d120047ca2561a2d793220df]
set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 365 1331 [0x3b441a457a43cad646155457645721da21d220b0220322b722b50600db470a1b1013a11598a460c9d4161888786c07388c0ab1c01b601104d8b8d980d0522fea8b454210748d9695117d16a003ec22b122af0b455a0c50748360274200fd00e71e6322ab0809d0218036c08aa47654260a2a74b22f63611771500c4013a37ec1,0x45a61dc45bb456244de18d165845a2da248cb4b88c78a80bd080a308abc7e1c538effffc034627ff62151678f62eeed1569136863459217776088bc29a01d3b459a0456244da11165916480b388c68458ed727451644260e3e056cef009088c59144910883458ab7765b88788b0cec8c49160915f8b1f441e43ced6200e31187,0xbaf71e22db08bbc45ca45b2045c645c22a2df22dd08b6c5116c8d831c3f2a044723f262dc43c3f2277fbc91930d40a19169916885a2cf0ed13a911b81002b8fc791668511a8fc6a3404611508fc59de0b2345ae3636301e232e23221a80b70823bc0d139916a85ff80a71f9c89bb82ca808c465402dc18ee88c40a2331f9ca65,0x453a444e45d245ce27768ad48a5c888c50f188545ca045be177145]) (by decide+kernel)
def stopd7_84:=stops 32 [0x7f777fbc14dddb742cdf4f0ff1441afce5df127d0ca1c29afee2c81c41d29fc5307226052802bf1c91afb84fe39af8010a6e29819bbbf5d63777eb986073b02bcb28a1362cf7]
set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 339 4340 [0xebe7fc080a358704fb9051276075524fc9051809da2bb1514e911483a2f9468ba48c048bdc8c0d1c1460245fe768ae48a6c889c50e8bd51a2e702893b03a30122f33b05120e8bfc8bc40745de03a2fd22fb05768be48bdc8bd48bcc8bc48bbd191990a7922ed22eb08b0cec456e03d64532451a444a442a0440a43fea8059c07,0x5f48d7848d69162915e914788298ea0c1c46a4230f6b94448a8feb3ba440242234e1121a7f6df59df2ee46948c348c2c53a24448208eed6200e323051518488d19d888fd53a11cdac8d089c1d783afd08de4cf49460e233e7603d48a8c88f450f1bba305119d01c30678ce7e83972623070a3050466c514f6062203447616538,0x30b14e1c9c0d15f8a8a448a1c894c8934885c5287d74d18f8036a463a4636288889451f4d143918c8a46dc20a8d1f4c1148a8c645f2366462e761874c13c918aa6f518988d8bd8a7d0544960a01cd081c2887c454a449229cd70054bd888c548c4cec31032665d0e991ab13a3113b0d5f43a608a48c25ef11448e8c530c12685,0x231723113ba2d71391b51453f916391609149910c832a323232101af541dd918791869dfde089549448a646e48c4428c6c0eec52a]) (by decide+kernel)
def stopd7_85:=stops 32 [0xb17f7df30bf873973a7b7df4ad5fdf7d2ad7f3514fa898002bd9fb0ea30dafe69e513ebefbbfd6146be19ebfbefbbfcc145be15e30a9fdf7d62fefbe617f0af2e54f6fbe94ebfbefa529447f0991458ff7]
set_option maxHeartbeats 0 in
theorem stopl7_85:stopL7 stopd7_85:=stopg7 (stoph 341 4494 [0xa1828217ac9bf8529c45bb146828c4467e237a062a467a01506ffe738149470bffc519d8019ef737467215028c4053b7f131014e466e106dd19a919987fe15192846621de01e232f232d466fe0ac4656464e1041b71194abf8e0c76e064fe8c9c1bf1c464e2820502c61c02b80d192849fc0a1be0bb289411928423760776a85,0xafe388d8c5063c8c0d1b0849fc0a57e1411b08443c46be46ba46b646b28c37c970446ae468a571e088d548d0cac469e17181be08868cec06fc70a144446a2469a467a46720e1be2357235514e3b1ff91c9f206145ddda3530211bf0349235100a8700a708d3c029c31c37cda68d342a1518fff7fe463ffd1a591a491a391a291,0x16e0c146c22a4e465646ba4c77c70a00bd0028c2335236547be49ffd1ad89fc1d955c051919891b181df651ac8dc4002b9d88ca46f82f1c18edc0c9fd1b18]) (by decide+kernel)
def stopd7_86:=stops 32 [0xb7b5d0e360b3b3f14c0cd7d130033f18a3099afb616f28df5f7ddfeb0a28c067a5f449fbef981854fe29eb7ee4ee0039d9fb0fa310944fefbeeff5851af867afefbeeff30516f8738c2a7f585cedf]
set_option maxHeartbeats 0 in
theorem stopl7_86:stopL7 stopd7_86:=stopg7 (stoph 339 4527 [0x8409f91ba9ef60b92951b9a9c05b8428ec014e03b6645dc4021e151e7fe14a02dc3ff46e2105d7e5151a764173bf880a73b2efe028453a8dbc8db4c3a98ca36b118d380bd0028ddfc45209197ff8b18e77e2a2dbf811c4acb6d5c051abf046d217bf8b8a893b1ffa6323ffdd95ff81b75342802dc06152f4663a8d9c00a7544c,0x3951c291c0849fc0a1be16dc7da38123830238f080b708e340505da38b0a38923870086bfa984c729c5800a73ff0fffbfa385238311c102950a910602dc29a3810ec45309171c11017a8c77fffe0200b73b1566c1de01e237f237d463bffff076237b23797b01010a06148c036e11bb8146ea46da1362c0d1b482bf06bf051b8,0xf78091a39d074736470a47060a77e43a020d01a38f0bba747321b7016e471a761896311d97da39714a04710547120472a11c9810a8e1c27328e4c1bb18d1c89d8953a94da40e21]) (by decide+kernel)
def stopd7_87:=stops 32 [0xa8833a8ce6871284baaf8b7aba1c682ce9fc25fdf7c52fe410323ef8e5fd12004fd220c4108995f19d425d5fc5bcbe871b059d8898018f8ceb19cd8712a304ba50fdf]
set_option maxHeartbeats 0 in
theorem stopl7_87:stopL7 stopd7_87:=stopg7 (stoph 581 3737 [0x3bf8b9b8a9701f055c8f823a301c5fb81f290f7e201a31b8a97230300780834068e3c151b791a487653a3a101406dc05b91c68779dfa3473b8f1d80d6c00b72389053bf468a11cf91c991678a34803c04020a8e1c0a0f1236d234301ec9163014e46d6ffe7c6c3ff76078e4319e7d0ef0ed2a313b46014e59d2317fe8d05bfd4,0x35b002f451014600cf80a060a3b708ed4213a3b323ab0a0ed14d8acf958e9eb4c91014610de472dec55084b1cf641e08068ecc5f647246e2a7c02f400a32b91a3b10b1dffff8068c4fe6e20852a3af23ad0c64e8eac097ff9bf81b80620eb00bd0028c468ea5a6c89bffff238ef62a74502922cbf7dfcffe8e9c6e8e94acffe,0x1050e6e068c8f348f2c0254772476e0cba3b03ca3a311d102510aa702eca7167ffdfd1e491e3812880c4a9c7e3478a3701611db85017a04786161477ffff1800a3002f4ae8e2c462fff8eff3fa3c111cf1b8aa523bf23bd3b476a42ce032605d389bffff08c386ec11dd91c5930e0608ee43b0d81f2d0f7e09641bc8e6bd8aa3,0x3b4e1608cfe8f8c6e476dffd1f091efa3901c8befcffe46a3a22cb1cefc9fc556b7f047ba11ed8a223a30951ec91eba3c2823d50858124459df949fd1e98381a308f45df8aad006016523cd23bf0be7474a3e620e9f810680f91d51b8aab2b570443288c7c11e587623cf2b8b029203e5e1efc0fd83791d31b8aa901653b2825,0xa3002f423af23ad0849c8fed4e2d1fc8ffe8fdc3bfcfe8fd406e23f323f123ef23ed083c88b47aa059a23ba129fbf233d8e116223eb1ffc16681606fdf80bd0028cae23e94678ec78d45dfd1f389fcdc400518017a573b562347ca]) (by decide+kernel)
def stopd7_88:=stops 32 [0x310415f44c00c7eb2d8952c32f6564b0530335f44c00cfc629626287cbe297f448013f70b7863aef58e958abfbefac0cf4fee16f0c7289dc38d059d1f159484afa24004f989cdf]
set_option maxHeartbeats 0 in
theorem stopl7_88:stopL7 stopd7_88:=stopg7 (stoph 384 4606 [0x48f180fd855cadc116508c380bd0028cae08ba2caefe57ff8068c4ff18950404a2762d26adb202e9c4c998dffff8527f00d1a30e93a16385968877e64c4ec11653a478409642adc506b60051805e8a952746a02f425e8b4096918691061bedf2e4d938c978c0982d3e2946b0b014627d23be0402156a2b1e7b00518017a20f04,0x3418dd11a8b63a5d8c6c64bb11a96304a255d04017a762acd9879ec4005185803d42acd9ec57007a80142044b1c7077f014213718fffb60c76f23b517fe029c029549ec72305803d400a147238e0c710755b1e6b4b77d2936523272302a04598e91e5020d0abb080bd5405180146141d1760d405eaa05b68877e64dc51de2cb7,0x5c7192912a4a23ce1157a016e04311dd4a717fe029c028d3ba6548c42728029c2ffc1300f1d802f51ba013f5fe850c8b4a36a38123c3b8028d1fb43b83a152c963fff3e4efe387b1dd923ffb2e41de6673199a4897ffd1e80a73be72477fdc24128863a8bb0a13153348c5e888]) (by decide+kernel)
def stopd7_89:=stops 32 [0x20c0ca00398fc8307246befdfc93f8a6066be019ba418dde220e8afefde793f9060e6be00431b8a6066be213377ac8372513fda57d120047de2254a197a1040c6fac44bf]
set_option maxHeartbeats 0 in
theorem stopl7_89:stopL7 stopd7_89:=stopg7 (stoph 361 1375 [0xb46cc46504606c20bb91f16b158a120b863484e8f0345ae0a00a70ffcb96a389806010f013f3b3c6e005385dc7fe002dc276cc46290941947708f7934846040539d8a19b1b2d0870c5dca2ffc053a30016e48422348360c29ddc58800a73ff3656302e483e483a23d64ea241b3b28b077042d3804fc76c422b3647a5aea02dc5,0x4ee2e8b2290dc90d490c468b2241723ad020a437242f7b43361486a4866485a10c0c98274862485e485a002ba39994c70311d585851d7cff884c42290adeddd0978a90a451010a8ea51c482241e61d86ee0909c6ccc2621c317728bff014e8c28a41b0878ef4e2ecca18009f92128305dc8f9814d8563840c05b82880b700871,0x1217bd94403c48860487a27a7f6804c51485a112a3b5479ec28a42b24410542cef625010aec148820273d94a27e6c90fc2841490cc90f5eddc4206487e487a08fb89c565bea90a241323b30b47260c0df3cfaa41121d802b921c8a290a490ed1c483247624872107c91c88288ebc517f486a4]) (by decide+kernel)
def stopd7_90:=stops 32 [0x1e5622567d1875c3266be1969fda4ac5c28fe188fdaf9eea316a64fe2fe9fda4ac47e9fd31caa1d7414bf4a112a8ff1441b7847a77c0cecafc30a6dedb1145fa18842d3f861cdbc2253b8a60644a002828fbf]
set_option maxHeartbeats 0 in
theorem stopl7_90:stopL7 stopd7_90:=stopg7 (stoph 264 4571 [0x96ef8094a201a3c923c5070df0a8f1c91443b2a41515e292871f104a22348a2f7eca911c140e23c314230996a7f69134195dd3a44f3bb7f6912c908421940ef804394483e4c47820286f94f6e077c9124907429134912d1940c06264892f650249a39923d178652238a221c301bfa3c8cb5104a7b488a173a520d8521f8b5041,0x123381280ad01fd6070072a38efa467269194918c1c10078823fe4c56b8523080c06382c1e1bbfe995ffc70ddb101718e5b36917c9a455245d73a45b245900ad071c77c32bbe78d22ba3c77c148ba1d880897fc16702a45b04e1c3077cdc789164915c2048c7ba453091540940568e7d60748a6]) (by decide+kernel)
def stopd7_91:=stops 32 [0x382fe213223e6fc03f8bfb032c331fe4990295f448013f7df10bfbef864acf4acd5fc5fd032d3f4880c9ad1f2f905fd12004fc42241a319a318a317afe44a9f43266be2fe81965fd6b4ff]
set_option maxHeartbeats 0 in
theorem stopl7_91:stopL7 stopd7_91:=stopg7 (stoph 395 1388 [0x271404a081b566d346095ac37a46d12050ae3247f1f591523e923d8a091dc6d2c7bcb044e0c06e923c923b81703a6044e0cda4755b48b232be048e2148e63de5a47106c1703a60694e221d5e9891bc91b414e50f701ba01ca48d6a891a5c3ca467261881b03a60de9194480c54a05281bbfe6d24608dac0fa463120154110385,0xc925c92548404924c92445d6544662311491e03769234922c84042cda98078898c3944aec0e9945d87f84877ff19b032a2594380a75b8c304fc24296e06528acdbb0a920d1e1b5118290482c22ba41a4831440ddff369e304e24120573924492438102a4850a4810ed2419240932c703a650586206c0e9837a46f120708ae502,0xe092951c4852420e010b518aa5890b89c57a8348fe230d96d8a4a30ec242a4c5798a58e0a4a12483003c406524264c57881242924492438a484498aef3b0ca6d542621ddc484e0fa5a328609f8484e5b81802dc0b2814566dd892351e1b59182d0483c22bb41a48d1440dab493e493a4936420249320a6d5c60ac48342bac89c,0x3b86ec07a923da33eb22436494a8e121902bdc24a70a]) (by decide+kernel)
def stopd7_92:=stops 32 [0x3192102c29fde2657d1543fe0506eca7d34e4703164406ab03ccef864d88faee41ff117d14c0c9911f1f0a107e00330f9e5087098f8d70205ca84053b777479421c263e35c042029d6fa63cff]
set_option maxHeartbeats 0 in
theorem stopl7_92:stopL7 stopd7_92:=stopg7 (stoph 361 4377 [0x4931c9314549864d5d260925f925e8a92e4489498b01470ffa4bd0aff24bb02d524b90afd3bd24f924db6a9306624462442057d85139925b925a9dd256924e8124b8774956493249268e0bbc59f6b90c18890f89ca2be414e3bd2599258836292bc92b492ac1b1254804149261254816ee0484038c924491f448740691fd51df,0x5ec5878c3c29235262c342b00c365b71c1280ad01fd607b7d283beeddc919b58b0b24d30831d0b0a00b714349b21d92317b1612049a2282e30824d733a4d524d3093442c30176494e150f0ddff499e245e160e0441bd852669246801e202922d6b160a7701c649822456499601ea497e2452b82769932f2306a244e1606d6932,0x926f8247ed62c6c144349ca1d923d7b1632049168f3d893f8c7126c8526685215895910a36fcecf265f460e45a94554452476162e03fa1277849da057e0d24092759274bd8939c224e502bf01a4e30937407f4936c48e5ec58a88c4494649420d2409234848c248be246e4c58981149c649c24d26f926e93161e1349b6038044,0x93f51a4fb24f9029fc789f94a93dc93d493cc93c51c163e1038e242704448ef1c4c0c2896cd9492093163a12739247]) (by decide+kernel)
def stopd7_93:=stops 32 [0x57e17291bba59a0fb9fe207753e9e4709fc735f00219b85c901a7b4b144a35fdfbc664ff7ef103b683c8e0bf8e6be008a55b882734fa79033d2a2384fe41839afbedc033f48bdc40c6be45214efb]
set_option maxHeartbeats 0 in
theorem stopl7_93:stopL7 stopd7_93:=stopg7 (stoph 313 4735 [0x53bcfaf98c38181c3679a37ac94d9a060101470aabb3ccb5028eb26fb0ff83503998254fc979bc709b8df6afe2ca59f8e27e2f6d1a6fe5416a9581cd27f5b62e1b448f9a09f80a10b2754da2c959fa9b65bad164611bcfcf318e14e408416a813fe2d9b4d004a61642d7c03c0689ff8f017d86dd417d86d8ac332d4012205cdc,0x58ea080910175f09794b5cc03c16560dd40f5ce2f497d403c296cb368a693486d49b5e424a8d4403cf62259a45069375f3d82145a1eea7e05f23161e72f0be46146b1e434114fc09a6e248d04dcdc489a8d969bd3c6208a451041a462b69a08867a09b89f80d045697c8c43b6cb9ae9bc7007180908ab88dc4aa5fc69506580f,0xd8ebf1e15337]) (by decide+kernel)
def stopd7_94:=stops 32 [0x41e63670cfc82800e51f3cc70bdc4106ae791c27f108921f1bb63cc70d7c00c52e22125f3c8e0bf8a60e6be019ba418d5e11088883c819e9511c27f20c1cd7d133f00202e4fb7]
set_option maxHeartbeats 0 in
theorem stopl7_94:stopL7 stopd7_94:=stopg7 (stoph 367 4771 [0x49440b3953e86959c957c3af9ff02028d60bec21e2565025694658e0952b392b2803c12a5632561255f0184b124d0b352557255354bf1c1964bcd8c7ffc39d00a480122f737d1373092112496166614aa20dcbc3c6956c2cc553736957495642cbd54cd7c43fe1b4ab64ab28e14c23809248596828ebe2d2aa92a78a87fc1d68,0x9dd2c1842fa57d256f3ba5811634af2289614960d05c8a581082d274db68d984d049642cfc0247054ae64afe4afa4af684e52bc92bb92b792baa1390c4ae6068a4aca0d925725710b3d0b4ada24aa771793812100e325692563039f17c0aee95ac494cec07a852b082861e3110a95bcee01c3060e5c9895b4256b025363cf058,0x596ab147700f51267126502ad0b490b01c612a58100789644047cc3f205aa4556c0498dec5a3809b810a02963d044a58d258b02c038624252498826a598f0b978b538aac8a3a8930b58b4514a5f128a62ca18c62497c98b43014469ddca510f04a231e1435c715c4b0a06ba36de309e24ba24b605a0852c492bf92bd92bb92c3,0x1dc5a5831407a8a01e0b01ea09ca2ed2b58a91cc3d22247221a59353826dcc614406d]) (by decide+kernel)
def stopd7_95:=stops 32 [0x10e071f1c104e97302259b9836aa10326d7cf27f7e7906061038fafb821727f7820f31b3860a67e418f9f1c894fcf3033d9518e19bbe5c83032b710394b803cbf]
set_option maxHeartbeats 0 in
theorem stopl7_95:stopL7 stopd7_95:=stopg7 (stoph 485 4810 [0x16aa3333147468f4e448dbd8cc28c2b824e616a604e2026e6e24281e7ec403c124e2d62d44018ebe7fc63958e09409b801e20129ff1d7ca94937b58b4f679e601371feadebdec8e9c871b7919831855126d0b4d6b29b45a34090a5a57a0bb96734f64c9b751853049ac49a40a442d2c038c2349d8f98e364c865a81b27d41488,0x459ae62c424fa08fa16b267296a543d45d5bd0db0da6db4592e9b7f185b049ec49e40a442d5c038c03d50d0975c691750ca1ffd7f305220a9edb3d8e7b10a91600f50ebe7fc0a01010cad32248038c6d1643b50ffd4d7c75d43d873a9fa0b6a8d568bd680f500e35449ea076d162ebb53a6df4616407ff5f01ea24ee24ea055a,0xa2d9bac944812680c9b3281c301934799b43aa75ce1a227572775c128702d7c23b811d064e5f28206c5ea98ee5284d166d772afe4a144a0c0d342d740484501c60da4ed7486050364fa834d004843b8ba701c676070c02c32710b4e00a108acd92813bb7101ea16048450386101ea770ea070c5493fbd8b5b01370201c302bd6,0x8a50d173d2526041d175d83d13ba67d910a272346e04664c61745ab455d45252216d6282093d37b13aed03abbd73cc08e801279f76b998eb2eb9e8743b77bafbdfa4a3c2da415023af698e863b934dacd2928d08b6702290193011d553161d537700e18301cb932a16a516caae7aea2d8c0d368b2516049a043a71cd62d84146,0]) (by decide+kernel)
def stopd7_96:=stops 32 [0x3c9fc40acadf70291a2575ffa0fd10e7ba3cd7df9ee1af847b031dab881a8407db5f7ef3cbfb82de28835f08f21018e9ddfbcf1fefde19c27f9c9e0f711893eba3cc0cf6541038fdf]
set_option maxHeartbeats 0 in
theorem stopl7_96:stopL7 stopd7_96:=stopg7 (stoph 319 4872 [0x10f62d91697cda6e4a7c08b57a620c045a8b2802846d3716e601ea769acc61cdc94ea2c911740e680dc28079510c4a0808844a6c2dc435cc0e1febce851065e0389027919ea6ec7e9e9341cbb9b83185f1299129502290b6d01934ad20934061c1d411485b2accae95e7494b8aa75a6bbe819318e86070d29cd69aefa6bb9a75,0xc5b0ba4ab5537030e77e68361755fd8b830d404f285d3725527ea4a013704a9c6e2e0493a2034c4a946e2dfc97a30fa2df59f89d37a8b7b1b04ea285bc9176a034c0bf835141d372546161d399a43d871007a8014210baea6e0a8d1a3e91a0e89444095085bb88c50f4100f0dc1024205afe6d05ba80be8bb53701c6024204f2,0x335dc114a27495aa01928878dde2f495ba019c7d2892b30b10f18813c6d7a1881bb64ac498b8b014164e443d363c0c419791baae12f22e1ccda9bd455da76af5029a3e4dc28c3089578955845c28587284d413c811493f5de659c]) (by decide+kernel)
def stopd7_97:=stops 32 [0x8822e8fefdd14df4335d1cdf403354831ba859a7b0922208b8a6a7d0db40a34788c728562860a8706bf86897d40796fb6101a2bf5fbcf067a7f0f740d93ec40a2a7ddc95a28b62bfbf7d470ff]
set_option maxHeartbeats 0 in
theorem stopl7_97:stopL7 stopd7_97:=stopg7 (stoph 389 4896 [0x7c0f4fae7b8b97ddcb17a4af5054941a22f2f81f9a6fb1ba61c8832f32765b1fa21cdf6b1c37d001a6150928bf8b6a1aec6e9b8518d509469214ab439d8fd3d8a7e489322c9359a1dec8e82c4048a5e0c9332549b40e1eec9e851065e08ddec71c0e028426c0508b7192b90701808331a80285537007a9dd4a064d17b9c61cdc,0xc963a9a4e0484038c061c414a1e839f17ca1624d3a752496a061cee93ce7e896089280eec29afe5f1726cf834362f6cc33896285cb8afbcb3332a90f352fdb01c6024237125fcdc589618bf51b60df796bf8b9567ea2f6c09080718d62aa58c9a99665f3613eeb4b74e75ff7077374d0915fc0be545c98104df6af34bf72f3cc,0x8f3305f2cf7a8add64bf40bd30ba81f377165178c7f5d47726ab92fb0bd10068c07f62ee5beb072eaa6352a2f5890786f9e12f90bcf009d40405084bdc22f34985443e0bd62a1e1be7c703e0bb78f8068c5282e6c18e014100729e3e098b18e0b9b00a0897a897a85e5879e03503c70441105e12]) (by decide+kernel)
def stopd7_98:=stops 32 [0x31fa31ea31da240afe2325f6a30535f7e7866be015bc448dddb08c8c6fa1a681665fc4848fe29819af8066e9063770b34fe124417d47f14c0cd7c02b711748ddc94d09d57f1df189f434d3f8422eff]
set_option maxHeartbeats 0 in
theorem stopl7_98:stopL7 stopd7_98:=stopg7 (stoph 351 4928 [0x2f45bfe6a1e0c7079e02f3c159cd7c5a6ca25179aae079cf040fcbdfeb1e1b01703807832c17179616a359b0d08d6a8b486fffc68487660819351a0b3736098087685670ff9b0a30dae6aece5119bcf0d9694e849b00bf30dcaef9c61a145e1e3ae65425f3c79c0a075688bc404da8f06a3b8e0cb8e73ebffeb1c786c5e1ee07,0x18aa8bdd3b8b4dc62e6d0926a72d2c7526ab92d3717b6d68866d569b930931531eb44416d8f2350c731750639cf361359a4c1c0bd9014515f34da69b6a6dcca80f3c40f9ef038511788031552e60345a1c25ea018a104311601cf0c7159b0df5260a17ae00f035718e73cd81fa93030bd51614d57c9a81c97a85a98bd3545a6e,0x2d97ee073c05156cde76c5c0e780a28d9a7d56dabe82d1acbf71a999f1b1b62e2f7411f9fa443e66614e50f7173922333a0]) (by decide+kernel)
def stopd7_99:=stops 32 [0x5986187c3e411fbdf7c32fefbe297f448013f7df4895aa95a6bf87ea7d7e78660a6186be019ba46ee1fa31be869a059c247f517f7ef20bfbf78641cbfa24005fc448ff]
set_option maxHeartbeats 0 in
theorem stopl7_99:stopL7 stopd7_99:=stopg7 (stoph 422 1521 [0xbc4059429bbc2c0519376831037cf262603e9bad5028a039e0c40c992b1937093749373853728dc13688dea9b8c53601cdc9889127a3854dba166d3678dea0514073c0189b749b8429b7c2bcdc987840c9936e85a61c031631c566c37a6cd130d0d40e780a28410c4582957c90ec90ec50638acd814506f4d962616a89463c11,0xbdc6f54d564d061774dfe262e3725f6769bc4849c9aac1e34dfa125fa16ed3779dc3c695d4069bec6e9bd4ed376909385a3b1078c4dfa4e0214dfe289bf48ecc2d37d83040df3c262a25f24de62a059495cc959c9aa49aa49a7c4bdc95949be49bdc4bf49bd49bcc3b4dd64ae225ea259e0591f005e8a5159b043785b89bbc29,0x938f94382c0c017a294566c10de16dc40b284e2214e2602ca14e2216028c8ffc18295cc959c8494849450a06d596b1005944c6c1bd383aa1b2d5e26324e0a2a84a49c3c9c3484a48abc9c2c29594512a5650c704dfc6d8bdb816506c39bfff6c28cbf70e9c2447c0346769c1c9c1495c404f4e2669c0bfb82703463ba7012b89,0x1803c4224c7c6f55700519378840630e094da71d27150b367ccc9c246f54e364e2a3ec24e32769c4c8ff4849c2ccd18230e0594ed38a8fae8630e6e4c749abdda7113b99a5089c540094484a49c5c1e38d38a8128]) (by decide+kernel)
def stopd7_100:=stops 32 [0x1e1ab86ab03cdafe25bafcf0c29afce5df127d0c39afee42574fef9f14cfc331f1c898fc531720addf2e003302851b8a5000cc7f82efc8623815f44918ddf3e299f8663e395f869a46370b31430f9f]
set_option maxHeartbeats 0 in
theorem stopl7_100:stopL7 stopd7_100:=stopg7 (stoph 419 5007 [0x437710cbee5789bf640b5a8ac680997bd8c0725d203c400a36b444265a1180a19a06ae06bae3b1bb2fb87a260852d662656f6300d1fcfb4874638254c3c1042652118028f0aa1c8824c9c0bff0ba818ef3771627f891fd751dc401e22949928dc5fe805e95c762ee2070d5b7d62132308bfb016a2024c8422fe42e3863a54377,0xe6267618260078a5a25ec2ed1ed6ebbeceeb35a6a50499c8608840078828f3cd9ac026e1a81951a9c951ba319b3187115266e181e15680f138b381c9ee9febeebfecded2e9a3a05fc3500f04a6c79f1ca893356b181a288854732a52b382c1373e3661bd5266618160aa248bc4dfb205adc563c0933108c090b2a25b2734342,0x5c4023e37183a72640e20fb18368e144053a0c5aee4d2686a9b8251467ba25dcd4ea489a08dc60c831bf40e686a4b4f7cf03eae076fd282f00548dc4a8ec300c99bf43a606ef014c129d0f6f53267e1182e28ba8ec0cbd9abb8b29fe58feb297f23b933d7b182a007884a02f43b101bd95c5dc40e18b99b7d65392e374a336a3,0x1dc01e209a38dc61086db537fff5a6d4dc60eb7f26d35]) (by decide+kernel)
def stopd7_101:=stops 32 [0xc0d0add3f208395f448013fadd46413ff9118eafb5b68c328c2e95b2bfd6ba44fad9e30985825ed7fa0c5ba289d2e14d7de2ffd17d5c9fc5106be18e9df033b29f0cebce18df]
set_option maxHeartbeats 0 in
theorem stopl7_101:stopL7 stopd7_101:=stopg7 (stoph 368 4229 [0xa93639353934e933b8023a7728a67902d3ae9dd393834cea4c4317780a6275314a153e787ef2a287219f0705e982caee0bc53928408e9339932893513ba74d3b0c3897740e45180d3134f1b8c291188629d5c4d346e309c028c9c6c00f10511014e84eb6571269637184a017a1d8a751275513491b8c2300f11463cf628ff551,0x9ee22e046dec61a84ca2500ca20f0638214a0c7822144104118e0827ec120f0413978c3c14e2e10c5dc40aee54c1ed630c49d941829d276b3ba7692763274b14070861893a98a714e5610e99e49a761153ae93a48a4d54230b518a76702976c1530793b293b193b0931023a077289d1c526a6185629d3af84e52049e138f852b,0x11c139c4ede103e24da5ac62281328288036d1c4eee0c02921586f26cef6310c04d95ec6208a29ddc86349dd40a77306859c064c910484e454eda26c64c61f82713b9a9c362b0de4d85ec61e84022601328a250085803c129b15621bca4d7dac61d8a05240b97ef6d3b8934ede01ce166ed8ba630d421f10de8acc276d53]) (by decide+kernel)
def stopd7_102:=stops 32 [0x4ca3dbbc4ffa23d14418f8639040d4003ec81f1a08b17e18831f9c80d55060f367eeb12bd0c398f84493db80dc87e206c0fb20a48590825fc49f483072250024207c3e890027f5c295be29eff]
set_option maxHeartbeats 0 in
theorem stopl7_102:stopL7 stopd7_102:=stopg7 (stoph 398 1571 [0xe0c27811ca71bb919bd187d13776b18b20a1401ea0a8c24803c1b1597330520c1ac18ae4ef64efef69df431549de4137526314d41e1449b98628811057e00d3bd93bcbd889944a019441e084dc5eea214d018ce936422c09b7b5d59d3b98100e18a0936d6ba8804dc152668428b159b1b72bb8e09428acd949b5b5d439bb7187,0x12799137f7b18ce12c709bebd8c6502e705104f1220f3d851588028c21e0829e5c9d0c2e5fbab4f2ad60bac9e4c9d042cdab27eb18be0f85d65139d92d2a394e2c03e093c4f22013589e1c273f097dca4f049602daf6317c9e3c9e349e2c08ed3c4909e93c282a787137b6b18ba4f0a0ddd8d987f04de4316d1c288c24259309,0x6044e5e02a30d201506c565cdc148706b0111858a80441ac12783b377e310a2706d631bc2d3d793d68774f1a2a7ab6079ec4b5618da29b4b524f52f69e9c31acac44005581282d70ad3d2939e92d39221909f84f464f424f3e4f3a00ce548dde8ce08c418b5c8adb8a9e6c4e0431a40744080ab069e3c9d149e5c279301d1279,0x1104de18d988b05270e18ea4f5e4e5e12cb8402a0e558de08ce28c4493d984f62270ad631cc27ad01401c]) (by decide+kernel)
def stopd7_103:=stops 32 [0x61936bf5c643992d1b864d3f8e44547d09914c74f1825ecffa2bd7d7be7c5106063a03ec831fbebc52bf0c418fce406aabf0d8911f3d6855c5fbebdf3e199f8a63e41578e08963adcc1931c88fbf]
set_option maxHeartbeats 0 in
theorem stopl7_103:stopL7 stopd7_103:=stopg7 (stoph 314 5082 [0xc0406de38815dab63cf6200bd00b129b031584b1f6cf4f23e5b9401a2a782d15e5049606c3458e0ce8131c578e5fe41e53d9c9c68111863d95f5568955c671a78223549c5bd8c79541f631dd1cb995cee45c72deaeca152df5938955d8ee5b83b0a943ddbc7128bb940e1a9edf594118e503766c4137801bb8282070c155ebb7,0x2a9873622af84e0d7619182af944a196a6d5f4c19128e5beb3c6436500eafbb9405a4dd684e202dc5009081039824362b2e7a8e0387051dcd69431070ed750b7cb2de0f75945795a70ede056d1f0758c830234a2103c50305e7f35b71dd1b5771c2726b7f6ed50f3d9eedd58fb190208e31ca3ac293910363eed5fe]) (by decide+kernel)
def stopd7_104:=stops 32 [0x1a56079b5fc4b743761c7cfdc0d011393c2fef03626faf12f881b03edb78620d3c23c87063a7f7418730525fae757e3ab94224f9f432322a321a7f0c39af902dc1128fe18735f0894dc36a84b721c96aff]
set_option maxHeartbeats 0 in
theorem stopl7_104:stopL7 stopd7_104:=stopg7 (stoph 306 5098 [0x89cd8303268f103918f1a743a825b044e65ec64aa9e9231a95761d40c983a614296bf139708c910b2a0918804741bbbb8070c2efb7d6ee5beb1072e14c7789f5900b0ca829afebbc036e14d874a1b036ea819354a5a82f58307054770c5de029d4383234ac310a2e988b412fc32d8c8b17e00d0f2927abb0c12fc4a17e0794d4,0x438034b7d64ebc25139da5d41e475674b929e851e07072c46f1c674c62344eb44e7c2326c2ec0af8316081bb71c2d63041a993ab1450792947650109d9aec8ca1f5913a9472df5a11202ca01d5fd76e16a9e532504520326023a3be4e7439ba74c9468ee5d0458b44e7498c9707b69873621ec3945dd0292796bb01268310183,0xdd9e09679a61f34c3d44f3b771dcc591d]) (by decide+kernel)
def stopd7_105:=stops 32 [0x10477ebfb452fd0c41aece40db4a89e11e060d560d2e2418f8fd0dd871f2f6a01035581e6dbf136dc0a0dd871f1f70313c0d018ea73036d9519e181aa60c38b8cfdf]
set_option maxHeartbeats 0 in
theorem stopl7_105:stopL7 stopd7_105:=stopg7 (stoph 402 5125 [0x6479e79e6057c6655dd471da5d56b36dbcdf691e94e98e9ae9be93a3015f0ca1145d8a2ea8eabeaee821c302be4fda86ec2a61ca2e3b4bb46ced7283a8baa3a25b0c52444e840fc4327d98693b5eca1e940c9b609ae7aec941f88b74376357618193145350e986ef346e73d5e734c381937b6a2ecbaac8d43a79bb0cf2faa1d3,0xd3c0f78f71a92ca79b81f29e267f98b0049bdea0535eebbeea6f1c016aa78cd032bb4dc657a8f42d8e2c661195ad6665cf34ea528b436a68d3719560a5ccdb54ea6e329d5132d4dc653a9b6d08f4b7459eea5ea7e93a76b194a765a876dc691e96e95160eede1f4bbd2999dde41378a33a20ba28b628b178a4989d28651841d8,0x1f625be557281cb6f80723e48c88b0cff5888b299fc7005a93045a6e32d4af2a7ae3e1c5a604b40940dc55e0717bd8f3d81f0de4b1221e082c9cdc6598deae21f2e29264c8b117f700548dc40f86f5749e52897dd1753dc045c40dc37b937887c29f79901108417f70f632c40d23d8f07dc403de468267e2145]) (by decide+kernel)
def stopd7_106:=stops 32 [0xec9f8a5fea784770d818ebb33f14bbc3106bf392a06aa2bb4ff0c3d29f7027e1aa5c69ec3575a7d1a5ec8fc92d0924f70d5d29f5d6067e29778620d7e7206da544f0bf8d2879a7b0ccb29fdd60506ed88fbd]
set_option maxHeartbeats 0 in
theorem stopl7_106:stopL7 stopd7_106:=stopg7 (stoph 387 1627 [0xd11ac0fd3c50fe05d6143e85f380d153f58355812f1b8b6da87d012f461eda75507b282eb77e0213935582eb67c5a87b0bdb05d65fe3f0ddb17371582eb022102a1d40c7e6d35ea1e42d43b80de9f4eef08fc588a1d4024c54d5e1ae385110f3de9e17d80644a1a4a1cc1f0d69ff42fdc69e06446f557887c291f2dc5803454f,0x8a7950539b4eb249c218fc0f78016aa7a80f02029f14f03e6bf604552bfba7889f143ba3f103e58e47c0e2c440de9e115414b7a88328810b006880de9e73a8832b89f1500a107d650da37278e8fc4e751025713ea00c2c50f28e2a1ac6e4f151f9ce58e47c0e53c40498457941016a50fa50024eae49be0a675c05e70c45d380,0x5c285fc5100558760227010e422b0292279af63354ef1f230c9e58544981062651224c4a511e16a234022113c91b8cd30b3fa9f71443b5d3d444942b94458040a484068812de23bc5d3c068b9d44484068a9e6ea224a1bca21499b0f19b29fdf3d3fff80801490024deea1ec26e3bca14a1885961cea21c2288547d442942983,0xa2540b]) (by decide+kernel)
def stopd7_107:=stops 32 [0x944827d0cf40c73fc3ed9d53d8dba040a3f7d7f614cfde2ffd13ee067620c7c23c8206c0fb5befcf0c2881f2fb27a326a604ec9f9037e70a4ff813b27f3836d3be02a9d91f87ba06c9f6185153ef8c0bf]
set_option maxHeartbeats 0 in
theorem stopl7_107:stopL7 stopd7_107:=stopg7 (stoph 418 5195 [0x6a84028a281f35fb01b399ca4f646e33741164ae013d0073c2c40292278acdc49eb8dc66db2893764039a6688038cfba2c39c5a34fd607c0dc08b201b395e380484ffa2c1a0149471586f037f79cf55713f07a2c15a8a74dc9e9a3fa94f5735f07bb5cab45809301bd3c0f96391f038b11037a7f172529c4279ef7503006b99c,0x25d27c63719ca0c5718f0a05b7578ec4772691807f403cd13e17b19c60f6e30e6c40978dc670a38510dd8264f7c1e30c0af9d763cf6200a308785068ac77d8f3d8802f421e145a1479d8f3d88028d1c117cf51585079da8079ec0c63802f421e17dfc6496c913dd7b19be0301f8aa01fd094b21831d025100fc41ec1049ed840,0x2a041c93129f4801bc2155e1c1376f9187fff518f3d833bd1caae08d47f8c428bfa0035cae8d96819ce15edfe6fa4fa5ec6768469c015620a6a00ff0bfaae8d9694d3164e78d8e55586f27cef633ac51c69b8ce92bca5128eb8f893e53b579b8efe0e4a031300b0c76829888070a1e1b258694f31e274f11]) (by decide+kernel)
def stopd7_108:=stops 32 [0xd9e30985825ed7fa105ba289d4014d7de2ffd17d80413fbefbbfc5105be11e19e9dddfe2882df0c71594eec568c529edfde20629afb2d904047a067a063a0ac9fe2068029eebbd3ebfbc3ec535f4b920ff]
set_option maxHeartbeats 0 in
theorem stopl7_108:stopL7 stopd7_108:=stopg7 (stoph 305 5055 [0xa35186110eef491a8bb08391071c1f61a8c128bf3ba8bd087235176104a25b7d5c8c4b7c104a252ab8141fe304a519ee5172025e0ea2dc3f828b50ac268b3e0a8b5023f8cf507dfc0508a6c0419e60eac26781fd45685ed94a01bcae095455adf05e3123f76fab8822ca5be4bc6019ba8af0cf10a8b3012f461d45893d4aa06c,0xbc260a3840a33428d7061d3e48379e312627de119fa1dc4146f946e946d946c946b802be4c0e54f56379a0382d46a94609d8a30ca2f4a2dca2c5194161e32c70baea69051960b712aa42818a32421edf04c9fa858057c58e466f2c62444fac0cf9154699468a869519e519a7716ef1f01518a4fb4a32c1534a8c93b518e0d462,0x4f2169f2c9ebc9eb51a4de921bd518971749164513f3037d0d0107434a8e328c528c128d328c728bf3b86a3840df4a33d1a8d128dd012f461d46d83766f441bd3261d46cadca04]) (by decide+kernel)
def stopd7_109:=stops 17 [0x9965d147c7ec928c8e4f02650cbe8cc22901328f0985088e8976bf9b68a4faf04bd3f84ca3c412fe89f6026f0991440fdf]
set_option maxHeartbeats 0 in
theorem stopl7_109:stopL7 stopd7_109:=stopg7 (stoph 204 5231 [0xd029f1a1a0cb69f0547584c2ee48f87af0961b1de3e1877dc2a3a40ebd47280e47f597929e7e9f00cda3e22515e26ca9e7e08fc062ef104aa3a46f5e984549714f4526f51ce0ccb67a190e52ea22c8e0f717131a1aa80dc7207030b7149ee0b974f47130432df1c129d472818e099f89fb888d030093e96e898511d860df4ef5,0x770c77a8e700a712f236c0d78537fe4c4bbc035e05de25038fa628eb0b8829f4f862c19ba3e9f0547686d8ac3b60a8e]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++(stopd7_1++stopd7_2))++(stopd7_3++(stopd7_4++stopd7_5)))++((stopd7_6++(stopd7_7++stopd7_8))++((stopd7_9++stopd7_10)++(stopd7_11++stopd7_12))))++(((stopd7_13++(stopd7_14++stopd7_15))++((stopd7_16++stopd7_17)++(stopd7_18++stopd7_19)))++((stopd7_20++(stopd7_21++stopd7_22))++((stopd7_23++stopd7_24)++(stopd7_25++stopd7_26)))))++((((stopd7_27++(stopd7_28++stopd7_29))++((stopd7_30++stopd7_31)++(stopd7_32++stopd7_33)))++((stopd7_34++(stopd7_35++stopd7_36))++((stopd7_37++stopd7_38)++(stopd7_39++stopd7_40))))++(((stopd7_41++(stopd7_42++stopd7_43))++((stopd7_44++stopd7_45)++(stopd7_46++stopd7_47)))++((stopd7_48++(stopd7_49++stopd7_50))++((stopd7_51++stopd7_52)++(stopd7_53++stopd7_54))))))++(((((stopd7_55++(stopd7_56++stopd7_57))++(stopd7_58++(stopd7_59++stopd7_60)))++((stopd7_61++(stopd7_62++stopd7_63))++((stopd7_64++stopd7_65)++(stopd7_66++stopd7_67))))++(((stopd7_68++(stopd7_69++stopd7_70))++((stopd7_71++stopd7_72)++(stopd7_73++stopd7_74)))++((stopd7_75++(stopd7_76++stopd7_77))++((stopd7_78++stopd7_79)++(stopd7_80++stopd7_81)))))++((((stopd7_82++(stopd7_83++stopd7_84))++((stopd7_85++stopd7_86)++(stopd7_87++stopd7_88)))++((stopd7_89++(stopd7_90++stopd7_91))++((stopd7_92++stopd7_93)++(stopd7_94++stopd7_95))))++(((stopd7_96++(stopd7_97++stopd7_98))++((stopd7_99++stopd7_100)++(stopd7_101++stopd7_102)))++((stopd7_103++(stopd7_104++stopd7_105))++((stopd7_106++stopd7_107)++(stopd7_108++stopd7_109)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA stopl7_3 (LA stopl7_4 stopl7_5))) (LA (LA stopl7_6 (LA stopl7_7 stopl7_8)) (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 stopl7_12)))) (LA (LA (LA stopl7_13 (LA stopl7_14 stopl7_15)) (LA (LA stopl7_16 stopl7_17) (LA stopl7_18 stopl7_19))) (LA (LA stopl7_20 (LA stopl7_21 stopl7_22)) (LA (LA stopl7_23 stopl7_24) (LA stopl7_25 stopl7_26))))) (LA (LA (LA (LA stopl7_27 (LA stopl7_28 stopl7_29)) (LA (LA stopl7_30 stopl7_31) (LA stopl7_32 stopl7_33))) (LA (LA stopl7_34 (LA stopl7_35 stopl7_36)) (LA (LA stopl7_37 stopl7_38) (LA stopl7_39 stopl7_40)))) (LA (LA (LA stopl7_41 (LA stopl7_42 stopl7_43)) (LA (LA stopl7_44 stopl7_45) (LA stopl7_46 stopl7_47))) (LA (LA stopl7_48 (LA stopl7_49 stopl7_50)) (LA (LA stopl7_51 stopl7_52) (LA stopl7_53 stopl7_54)))))) (LA (LA (LA (LA (LA stopl7_55 (LA stopl7_56 stopl7_57)) (LA stopl7_58 (LA stopl7_59 stopl7_60))) (LA (LA stopl7_61 (LA stopl7_62 stopl7_63)) (LA (LA stopl7_64 stopl7_65) (LA stopl7_66 stopl7_67)))) (LA (LA (LA stopl7_68 (LA stopl7_69 stopl7_70)) (LA (LA stopl7_71 stopl7_72) (LA stopl7_73 stopl7_74))) (LA (LA stopl7_75 (LA stopl7_76 stopl7_77)) (LA (LA stopl7_78 stopl7_79) (LA stopl7_80 stopl7_81))))) (LA (LA (LA (LA stopl7_82 (LA stopl7_83 stopl7_84)) (LA (LA stopl7_85 stopl7_86) (LA stopl7_87 stopl7_88))) (LA (LA stopl7_89 (LA stopl7_90 stopl7_91)) (LA (LA stopl7_92 stopl7_93) (LA stopl7_94 stopl7_95)))) (LA (LA (LA stopl7_96 (LA stopl7_97 stopl7_98)) (LA (LA stopl7_99 stopl7_100) (LA stopl7_101 stopl7_102))) (LA (LA stopl7_103 (LA stopl7_104 stopl7_105)) (LA (LA stopl7_106 stopl7_107) (LA stopl7_108 stopl7_109)))))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 615 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 32 [0x712823e409f4085422f40df088e80521040c8397d448013d4883104226428859092285f4d21c5e432502ec1234a906ec124801ef415d04fd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 1340 618 [0x73cca8e79e79e621e54a6c7916cd4acc92af3cccf380e4ac4536ccc6a399525e636dccc756f65747d26aaf3cf304ab9ed65ade8725ebcdb6254a951a86635575cd075874cc979878e3bd23c120dadbae79abae79e798e8cdbcf31a88794e4f984348e34d55d4a952a54a952d4b6fef4cf333cf3cf33357510f29e5d738e69edb,0xc6b1c9a26acedfe79e6497352cd93540f3dbef9de8504a895970483ca5d23a4964fc8543dbae79abcf3cf38bd25c88e6d8208573ccaf399e639e6ae9a97a248b32f0bb5ba4873cfbe7a4acdb33cc6a25473ccb537d81d22e5582672bb9c4ed7c76b2f77532bdb6461353379d8bd2b9e79e6aeb7fbb7b5cf3ce5d41b54bdb71e5,0x4497ad7e1e1350df00f073cf367ae799fea0eb7e907917a53e987844cc70c691964e2b1ac72969ab3973cf3cf31a8e49f4a7690957d06392e25b2a654d7397ae031ce70cf33304b9e6ada2659b5cca836639a8e74db6e3543c4bd19f410fc17ddb3dae6061c8dbab3f2f7377d77df49492564a291b4e40a6667996d0f8d1ae6a,0xf854111925e46491b253c95125ac99b272c9e7225f8f33cca96a0ad2d36b9f362749d58d6395ecd75e4d254f354f35bdceaf4a926a81e62e9c3a082092ea1e14b31c38e5df3d242b2ed809999e657a5ba5fadba59dd2887973a6ae835f8276e92324fc94125b49a121cdd9127f18e73d3e8939e79e799554c4e87af656769edd,0xd4f3d9dce5f4b7652744d9e44e26a701201e1ff5cf3ccaddd3567ae663a67ab7acfba7a81e11d213920bc43c34663887c96593ab1ac72e39ab39fe59d25ba5fb9cfee7e7a58d29fa0c725c4b655199ae72c5e25c326be09cdb1e7da1efcd6f6a76b9e79e656d59a80dae26b9cb69b6d5fda7bbd01197a8236ea21e73e840c829,0xf03209bd276ca5928b485457d39952643a79e70d2bd5fd79d99dc3d20a48f92d24e992ff9566798ab49749f56756f5cf64f6f77ff48c9100f0a390b198f39cbee4be935a4e693fe5179492532953a55dff1c11cf333e6fb487547473d2d9e890f221e13d215920ed72085cc89a726a49c327d4a2528fc88518e73978392dd973,0x5750426ef726d0406e6322dcf3c6eb79a6ba1eee4939911352526b99cea8ea9ec2ed0ed1ee1ef5e92d2524a8785dc8644c791fd3f3cc4a66b6ea6849a3273c9d127bca252954a6d2a24aa92afdd6410368a343d7318e739c4c98f4d4bb3cd4b4d39bac4974ff5c75cf4d7d23243e4ee7994929887856c85d4825b75197ac785f,0x1cb31e27ede1e722132854a3529b4a9d2accacf2bbc80c739f5c7cd125474da24af4b7732ae732924baf4f836ea28b29e79c7c046b9db71a77a29ba2aeddf22deaeebaed3ed4ee2e90f25448887866c86d4c783f87449ff287c954e957256c938492ef9ec6475c9b6e373893bdcfdf732fe43dba892f51fc4c66a1edf2e43351,0xcb9cd4f7345d4c5cbf4de717351e2241b5cfa79ae66fccbf6a83b5cf3cf3cf306d4f1645f3ccb5011b6e429ea04e51924f36d9a9bea54a96a6c125db269fbd928bd0f2679973ccb99ab4a3762937d73ccb5cce8e6393ac8b95cf3575cf3cf33089b71e4b69b6d2bd2dd51d18f46bd089d8bdbdddbd2ffe925259c985221e1b12,0xccae79e64fcf3cf3cc03c8b6eb48bd73cccf310427279d7ce79c72a2e01e59e6679949f9e65a825b2a01e42e19d36a54cf333cce741cf49e71d23d84d7]) (by decide+kernel)
def stopd8_1:=stops 32 [0x11a3e8a420819072fe013f488210a2125fdf7a5ecf8c0d1816d01863f8a420819072fa890027a910620844c8510b2124509a12910468fd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1293 1144 [0xd307467fee9352397c8169002fc18b2cf8b26395cf31aef13996d2e349eb99bc6b1c02b2abb6ff3cf33d39a97f49a8cb4ff42c2e85bbd8e2007955bfd3d21642324a14325148827d721613efc2f319995331cf3044c9e19e6545c03c8fb2639995cf327e79e79e61500f22d8b99e654cf3ce304b643493cf3e730cc03c85fbb9,0xcffdb49dd21f9331c8c72ffa700aecf3cf3cc02ee85d8c0a895f444100f2a9be757201e573cf31a96b9e67ba7fad7a3ded3ee0ef6e812524f49752139af272cc9921bea2015957a792e79e79e6205444ba4fa05dca7a2208079575c02a2cc06397f867999825cf3568169336b99506fd5351ce5b4db69eeb4e8351003c881dad,0x56ae70d96d35874b9dd7c41a8801e46ee907248c9492165215040a413364e890be22932f9ee403ccf32a5a82b4b4dae643b17a4e6f1ac700acabac05680356a9735fdceaf4034ea885e5d202493909cb29112801e55bfe179299af26c4c70f593a24cd0199a25df013333ccaf4b74bf5af46674a9dd5d2323642624296b268c8,0x46397f94032803627fd4f3e7dce9f4035257d110403caa25d350030803cae79e63981055733dd3fd65d75ddfd1e791d251c9632624827248276c9dd2844a13213a5129ac8be9c90df5100acaa04147f806a473a77b9d6ee7fba01b12ce888500f2a86fa889499e62f10a0212e81a713e8173cd876b76b9e79e799502e2a80d03,0x3864e2904400f2a9e127f48087085ca623d28fc882016109aca812a94abf5ccc79e70d2dd6dd85da9dd3d22649591593c02b23799e62b49f4a759f5a75ff68f737486924a42964b7931e4da93a64fb900ac90494624bfd2e94fe54b927d6526f8e08e7999fb48748f57f47fd1c3d1236412d24c293564392418e233251469ab6,0xf019228159544df5042680c91b4101a516e79d36db8d2dd0d740abb32326a4bcd7331d4bd4dd8bda5da7dcbdf1d2664a590a801e552e24c993664eb93ee50992a0575547e40232005a93e952655b9a7d852af040da28d8eb98c72ff0043802baa94064aa58698dd6243a7baf7afba70ef1e92324ec8eaee799512052fe433e41,0x92fe4404e493d24f59416506945a5249118f1449156e56695e273fb7e46397feb8f805848ba148f497732aa732924444c03cab9f8119660235ce5b4d33d141d1274a27ea8eb5ed4ed5ee2e911254c86549b7207eca1b28dc8a51294ca7729e4803242a94abb2b7cdad201e1006f081194b69a058467b9fdee65fc8891807956d,0x402bb3ccb98ad37f31a8bcc1b502803bc00d90ed29dccf757f403c6795175571e565e382f50a05cca13cb9850be5b029991e98ee7995cd5818217e3c1798db1733cc6a5cc11a4e36c9e199986259fe3017ea96cae79879e79e6af327f06802fc2dcc42d8bc78ed86cb48f497517453d16f41ef5f76ef75f4ffd24249192ca4be,0x9b509c465c0a00d7002ac5422741bf657410a1ee9e22d1a8dbea2c76cb75a5fb9e64e77a0127008747055755f465d8e2f63740f30bf016257ca8ba8cd8688814a829301a7eaeec2e80784f2a4eed02804240622bbb0ba0500ca21dd6801855133330d68201016be202cc5a954f5ef6392fa95b681401f2006f84974ff48de740,0xae799beb9e79e62e6d170d3daeea7a00ff16381b5ebcebdeceecfe89fd7dbc043a1a2d1f6a58e079e7fafa814022a00748aa3acba4733a203dc01bc2be103b51b7c1014980a6bc]) (by decide+kernel)
def stopd8_2:=stops 32 [0x13f4883104226428859092285fe84c5eca540ad819502220290820641cf904ac0ba8d802a47f448013f48831042264288590913e50ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1084 1493 [0xc9596301c3014300c30040bff462ff42fb4035fc72a03790bfb0bf90bf70bf505063831cb64b85058bf30bf10bef0bed0c6493d658ad9c79c17d617d217ce17ca29c5f18d8b96c5f0817be2705ee85ed84104117b217ae17aa17a6179604280944178e02d3540fc058bd10bcf118bcd0bcb0ad9c79c1792178e045e2862e4acb,0x124311c0c450b0318861882186201012a8e5406d20a30fc30f40c706396c97061d861c8160630dc30d430cc230c42ff431d24f5962b39d9c778c2f0c2d0c2b1b172d84e30a4309c3094308c08227e5b0610858307c18c1d0c1b0c190c0f0bcd025b0110061aa89f8305c30540b0318261822181e15b38f3808c0d0c0b0c090c6,0x7378c7d021f470a31ec31e431dc31d40c7046fc06398638818de18da0c062c81896e776310430d4306c30442ffc2fbc2f542f4c0882fbd6c63589e3163a4378c6902074b8c670c650c630c610c5f0c5d0c5b0c591443ca727004ca384f39d58315c3154314c3144313c063134312c510619818328f29c558518f92a209247383,0x904660a73f3c28ca90ca70c890ca50ca30c71031cb61497011984650864f864e862e83183e180a17e617b617a20a5b063253978f064d864c864b864a86498648862d8189ae70621861b860e86098601860085f885ec85eb85e78638c6c821f12e2b191e12ff191ae728c8b0c890c870c850c8306320451179ed7b631fc517e29,0x2f432ec145706448198619820656858328418c951463b86318629829c9c61c860aa9e0b105c65f98b905a2a8af8fc65c865b865e865d8a7569f19721fc65b811d8cab02324c32440c754632d432cc06518c218a2188e18460a72757daf462e4190aa072fe3820cb10caf0cad08cab0c5f14627b9c6228610860385ee858c718b,0x863d863c818ce18ae1876182ed7b7e8c5c82dd548fa7ca7565f8cb947e331c338c3384050c66f819ba19b6a719b2274f8b8cd702dd03354334c331432dc14760b03192e18c632862a86248612adf058c5c8325540e3f94eae3f198a2fc65b86688667863887f1614b6c66687f8e0f38ccb53ab1992198a1fc66393e331c33143,0x434c434bc34b434ac34a40d270d252b04125c28d230d210d1f0d1d0b0b62e0d1b0d19465fe345c203454344c0d110d0f060d0d2b1a161a120683a31a0a1a0604125c29bb62e20d010cff0cfd08633ec33e433dc33d433cc33c4ac67786768104970a33ac33a4339c33946c2d8b8cd50cd30cc70cb90247c658865780c64d864c,0xe0d650d630090786c0a207540d610d5f0d5d0d5b14e6b802e454d8d590355c4e3554353c3534140400448469c868e897040fc678d050d030ce70ce54706a981aa21a9e1a9a1bf103aa06a586a48a760f3df2317c69651a8e1635140b8ab8e39e96c6a186a0869f85634f40d3b0d391b09c970ed8b97f8d37034d434cc344c33f,0x970a0d930d910d8f03634362c35540550f39e01d5338ef1b121b0e05e00cb030246c271b0a1b061b021afe1afa1aee1aca0a02024424b92f13f8e0d3d141a4211a1219da8e0d7b0d790d770d6f17fc40ea80a35d435cd01e3be30ad2c6b886b786b184067846b686b586b486b382710a234ec347c0d074633ac33a4082092e1b,0x51b461b421b3e1b3a28363c0d7d00d710538d53094278e13c03aa8e063494343433c473ab06cd86cc86c686c586a8840d084271b2e1b2a125ca060d230b1a1619de04100308]) (by decide+kernel)
def stopd8_3:=stops 32 [0x27e910620844c8510b212450bf9c60bd8f6815f04ca04ec0521040c8397f448013f488210a212a0851a050409c80bd0148410320e98ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1082 1746 [0xebc0eaf6b76f777f44fdbc2808712ed3e1a53973fd7c72a6ea097356fb44bf4d753f4a03dc218b23d9d07f00de0b4f56abfed29c9c97adde839dbe2201d55445b6f8375f9b35db4f25dcc29f3272bd43d040049b32ef4475d0c8fd173fb87a47f4f269b731b7d6dfa965b6d31d3333a72763d0162010e0181d23b5d03cc2fd5f,0x21f80ef080d908d25d5b66a7bac7a140636005fb38e6621e6142f857b29cb8822b8f3327d37dae79e6af5e703042fc782f304aca411c897011cf32d4b52e608d27139c02b833330c49e7f8c05faa4b8d4d208ac094df537e5e382573cc3ac733cf32acfaf3e64fe0d005f85b98510df5a4e4108897269b61a4ba1aea2eaeec8e,0xec709f1e2e122b2a2ea2363cb42445620687aa7affa73810645ff51de036849408480d4f5ff4012a021e84fd9ce2bc6d34404a85d244115d732a7fca0d17780d9b24e29f8101080b30ad722d375e74280fdc17eb2d1de0366cd7e03e400df734e748de74afc04fe27f29ceaf3ccb986dafd789a9ceaea2ea0da8bbc0417a8d87,0x1aa7ea16a048d00db123f8115003a477aa3a30ec713b17a0fe040300324201bdce17e0ffee38e3b50139c55889f16884850858e142705c6d89280d7002ad507dd05fd61d89d8bd23f01fd8016af622d2d4e72a7ea2d1acd76d34976a4e11fc4a496ac831f0049d1c149d4bd2387d03cc57c41ab82fc18faa2eb1e15ea2eaaec0,0x8e71950978e0b851d5ba8351cf3b64f25c016a0b511706d852ffaab0c5a200b512f5ccae6aea1cd0b9e62c2d8b8d45e71c278dfe01d497005f8172de79ab0ae621d4a24e8d017e19745655d73cc730b62e3b45db7da47aee112c50480c156fc880ff0c7035fd6fd97d0a20ec427c182ade73ab2feda2ea7fb5cc9c45ea0c151c,0xc371ca9d1cc091802939dfcdda0c7b03a522749ca3da704df9fc2929de798cf10406392f19bf99992ec693bae2ae8b0d832ba02e4138523006f435cf3cf367cb63cf5c05c8cf3cc5bae668d8d5a4bacf298ea6ee607e24e500112005f829099e150cc6a01bd0e66b88cb8df847a2c2b0eb1e82092e03ef8147d1826798d55e79,0x80650218b004a849e9c0d084c2968032affa0ebeed639794e8185a8500c2cf3cf9a7bb33bcf0a7d0cc3d161b079740658270a56e781bd575fd6aeed6377ce7638398bc065869a2fae6c7b9c75cc6a0d00c2cd9aed97abdeebe39977a2218b13f1272809105f0a529795ccdb2dcc037a2d4032ab998ed738c5f55fdbfe0190fa2,0x33cc26bb61a5ba5fa7fab7ad3b1fb33a55e806f51c0f574e70bf3b1c2797f852f2bae6cd7695ea0ed3e]) (by decide+kernel)
def stopd8_4:=stops 32 [0x164248a17f68697b17b0262074c05a9fef1f430408980a420819072fe890027e910620823899038407f81442c8488e285fc24c7d148410320e60ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1219 664 [0xf1f5e1f5a1f261f1a1eca1e060a0ed3060ebf0882c75181b7e369abba78fab0fa9082031c978edf1bb91f4e0447d2b5e3e943e6d18f910fa30f190f070fa10f810f510f350f010ee753c1f3e1f3a10c4282c7508250923f9ad3c7cd846de03e3c3e2c3d8c3c9c3e643e5c3b9422525590a3af43aec0824b83aac3a7c0abe9d63,0x43f646c11fbe1dae105c7ee81f760119a0c0e0fda090583f6def8fd90ace7671fae1faa1fa62bf2301f7211960c0a963f443f3c3f343f2c3f246f1f8e1f8a1f861f821f7e1f7a1f761f722d8b8faf0fad0fa5463e543e0c3d4c3ca43bdc3bac3ba450a3b0427c7568752b5e275b7bba78fa50fb70f0b0fb50f110fb30fb167fa,0xc3f846c101f7e13b911a20c1628739d5901b10191017101510131011100f100d100b090091b0fc7f0abf4ee59c1058401dae40140400c3b64138fbd08cf06091559cece40043ffc3ff43fec0c704103f049705cb72ce711ff21fee1fea1fe629c07f887f78296c57b8a3fb43fac6d9e3fa43f9c3f855f8fe514e3f8c24e3f8,0x827159cece4a3241351c970209620921db601f8211ae0c1a971e3bc823882288218820881f8207ae7207620728e10370100503f9426ca22b0488d5092e31c1270911081a848198a1949c42db373f92e2c131e15bf20621640bc102d73902b0fe30ac6ff00c81489fcb60234c4b851d902709025102310211be407c40754e24e4,0x7f100d27e415528ca8d20b10c83e883d85e41e4520ee1dbe09c7e2846d83088aace76713f20ea8e142720e620e220de20da049705cb72ce7566c28ae1035041ac41a410670b0832834fc831880a87fa8830882f882ea5e416c41652f4905710554a324154413c6ca08edd00fc3008d9060f27ea3c82c4320a620a277c827881b,0x13e213a2136213228421c416c103f084e407c3fa46e4f98e13c30b8e756425c06109510931091108f2b0842883c882c882b8481e881d881684a40743f9c6c771807e4811be030ab9dc290a3bc211a16062422c422535c90871085107710551b207229c8158271dc201f8e011ba0c26946546939d59b210605818d390810ff910,0x578e25b2186086085842fc19485e93e42f442ec42c442bd4f2136212221721fea3641ec4144410c0b0485b87738417216a07e680472830da3f56641048598bf0c856885388588857a58939d5a7c8568855821521fc853884c88478844882e88208205e20421fd6201a214a360ee5080fcb0238c2384a04861917e1c851885082,0x6b5e427c425441f4414c411c40c4408c3fb43bac3ba403f4408eb08e90187c9f5a24e7565f90ad5b21b24febe3f217a1ff221ae3610d527c5c86996890a3b0a2190d110cf10bb10a75be4274424c422c417c41140b0407e784724473830e87f0e73ab8fc85d8866848658bf214e202a2192363fa39210c773ab218a21761fc0c,0x1101090ff5b17087e887d887c887b887a9590f310f110ef10ed10eb10e910e710e55b178e084374436c4304242cc428c5212ee7211a20ce204e1fe216208ef30b214e799249710c85981b6438d1bc8103510e10525c6164485f88de4b642841906502437c102510070fef0fdb023b49cb82090dd10db018dbc8688867885e885,0x4bdb229e237925c564534148a5832292228e228a2286b62eae5c8a0a37907f032272227e227a2276089c889b959135011130522662262225e225a176c5c4895859129112711250ac6ff00c89189fc978e0b9121111f111d111b17f91192b0222e222a222610c888a7f19718feafc49c87f95910f110d110b1109110711051103,0x30222ee22ea22e69722fe22a2095e4311889248be48a288968971bb68e07e1125142202121ce23c967845f445ec45e4459c459445dc45d445ccdfbbd245c4116f116d116b11691be459dae45951c772188442d24252df8450c2c36043fc402c458c43941ef84584457c115d2b22b622b222ae22aa22a622a28c63822e01e0ed5,0x11af11ad046ac46a4469c46044594454d1fc86250ef4891a511a311a1119f119d119b11991197119533c8c0bdf22ca25c8c988fe47ea47da4228e161b0220a220621d28e092e2fc5ae1191118f118d118b1189118711816b948c288c18df23062]) (by decide+kernel)
def stopd8_5:=stops 32 [0x26e0d0409f80a420819072fe890027e910620844c8510b212450d10414055818d026a7f0951f4521040c8397f009fa44188211321434ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 1249 2264 [0xf331796d17d7343d71dcf3cc6a0d00c2cd5acd95d01220c560080b5f101661ccd5d126f432df4589f983a537f47e742fcbcae66da6e6017b16a01959e67fb5cd9745f577d02460c5200cfaff80862c371cc5d33dbd077f31ae375a7fab7b180cf0627099e79e7efa5eb3cbf401f200ae101be2b4ec1e95f894b8fa4fe77cd4df,0xd91357ccf30db2da69be9cea3eb3ebfed2ed8e8e6ec709e18c454102f600fc74e7048c92664bfd5e655db0d33d47dc7d03420c5e1bfe8fb58fdab5ecbcbf4021200ca8e0675e8b004a849c495913103295280615732b991ea1edbe80cb062d0053c00bb0862c36040c905247c84fcf02f6aebe43b56fdaceebbe7ba4bd401968,0x6ee5ec603dc18dc0115003a421883f82c9a92b24019200dea7ab55fd6d65f6bc7a694dbf500bdaa0b6df01bafcd1aad1d6d6a76e76a57abfaffb7bb2f5e3d001260c6a006b8015625ea2513c7430829123f05923251c802d54f269b731b7d6dfa8b365a87b17b7bb0bb9e5ec602c418cc012701808703f7a17e59cd484922e49,0x7745978e73ebd45d7325c5637f80752d802fc023cc4bc704cf3565a80dfe350a0951a9432b3ca4e5017e1b66654a8540b536223c408544b95cf337e79e7992e01790ba355acdb693e863a8faf7b67bcba404ebc31c8404389f69f6dae7ed727497a8200ff5bc28247491f227c9892764af9130325ebafae6add6892e96eaeec,0x2e4a23ec01430052cce14e8b35e0f42728ace767cf303f05cb72df393673abcf3cccc2336604882f502d611f2101de2880d9161a5baf04d467894469d03f02d6012ab39f30296c97065810b0044cec668b8c2a6e824b96c136cfa11d73cf30cb600b5035011ee4e5c4115c739c43168802d45bcf3cd5ebcf5021d0b9e60823d4,0xf099dadd09ca2b39d9c4fcac7982e5b964b8540d85565a9aec79e67fea0d012aaab4d96ea6b480a0c23fc0101080b30e63be88862c978c7a51ff4493d13f05062b98ace7280254475346447e84033e678e0628e8b1df0497a845e84bcc36080ba42501f2006f8bf5374a2be938e7b4f5fc4e93fbbcf303f118f06396e3afc233,0xfa0825b2876bf4bfcbd138f321a5fa3b67d3609475d8dd0427b5d127827395013256679ab11b2d27d29d3fd5fd3675482414070552ff0383d158357a5ee9ce07059e6ad21d3673480a3c240c010900862c00c2127a72df4012a051e00ca39d59b47dac69ffb4051e0306a1404a8ae654e191120200a799c405d815f431cf4582,0xc0e8f41b9dc3d37f44f819b5bce7771fbb5e76a6c45ea066cedca7f3d691ea0e808fe045400e9113a193ba220bbdd1ff67401927647e1ba88c7831cb718fe2579d5d406a7ea6d8d9b4dab5e9b27d4bd3d24417a80b509090035c202ac3933510c4a782ec74cdd23f016aa89f76d34cf5af437504b60241c25f812701bb0b1bb1,0x5101920680b52d72155aa4aabcc3ae7eda8d73cc2d8b94161501ac709e25fe0185fcc172d998ab0a24f0d2f839e666aca950a81e639db1704daed8f5a43a6fab7acbb03a7e488066c2434242c2203fc31]) (by decide+kernel)
def stopd8_6:=stops 32 [0x5360a647c016e0290820641cbfa2401493f14903020910620844c8510b2122a4a17f10f1f482065fc027e310421442c849142ff4820d7b18b7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 1012 2509 [0xdf59e43affa0e66fd73c697e82ca1b43d63d09e27405c8a54ae7986cf66fbe47b1c1cf5c05ca399864dd72a0d37f346ab7da4bd59e207f98b7a24ba8ba2528008933e3caab59b994a8e619bf5d7a82c97ab7e1b2335d059d5bd0730182f7e3c971587994acb8262e528c7055a54b99731b64f1280c9080b5543042a57a6631db,0x46801bc43a05238dd05d7e80eb46952bdab1edbf9a600da825a9bea2ed49b1e662e7ad4482e7f6389d3ca16d27d41d4dd0169d7dd2574b5bb5fa6b27814a895da02d3afba13d7e83cf0ddb52ddaa7e998bd336d5da67b99afd63ccc357d6bd1294048a5f1e561b2d2bd41d4bd00ae2bf2375d1ff49c9bda7019e280d73cc3f7c,0x3ae653d449eda5ba2f37413f40606122e10aaeb9d7f4f5332a18b0ffdb5f83030052c014314ae7982c2739d9624542b39d9eb1c284f98b03f05cb72c401b2101de0acf0aaea16a35043a8d45e74e52706d7f5568ba1d025d105ea0b0c244c1f8044c010b02eb991d427a8ace767ac70a144afc28634488a5d73ccdf5cf3cf317,0xa08aea518e5b03a8c3a545a2e92e027b479cf7fea2ea4fa77a2b1bfc032de6024844b804245cc03c4def7d891f00951550f0a5005d8029e2b9952d4101613b8ecb123a159cece0c70a08bcc125c172dcb1005995c0202104296eb9e6543cc5896e38217d7f4dc48d93f00cf8a9512ab39c3a9985057d12329600df003e41bf52,0x4107f0a0652d92e6e2738ac015657006b8410a5b03cf3168b10a47e34fb60b802d553a6e24a51f8049c03518ea5442a343a6892ea3e82ea01e51e8249c997e5cca9566884ea3b03a2c6384f2a026473ab2ffa85cca143566d109c974df52f5ef4a0612ba2249409145e78e0bbea5733da63a22e815ff458827b092312e146ff2,0x68f6df70f717441262043225ce7b7895eebedbcf21ab5256bf6b996b2e6fa82191ce8d96eb79a0c704010e1146836f2090c0a7435de776a3aafad3aebb33b37b5bb77b17a573278c4497837d4105a5c01fe8e2a12555a43a25ba1eea7ec72e741125a10ca882ea29f172da6500748022a57ae64751602203255fa6e24ac3fab9,0x6a2f3158dfe0192f9c705ca9556064b8025413952a546a2aea671c28bb62e01e2b53ade691e92e95e99e87fa516f5875cf5ff627687]) (by decide+kernel)
def stopd8_7:=stops 32 [0x6ad42082065fd12004fc620842885909228d08212025c14881c73f8a88fa290820641cbf804fd220c4108990a2164248a17fd013abd88380a57f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 969 2710 [0xc2fd8d6f57744a0eba666f88d4a02e4019d0e633c402528e13eaae88809af501100c4b5069bf5268b568008901fe632e8fb48753753f44467c72a2019d1437c40609bf234fd042a3ef822b2e62c178e1c925b286dae61446a0cbab52195579e79e67fa5732c76c5ca31f4cbc7329f0d1b1f4e79e6aeb9e7991ed46b9e7985b17,0xa5ce8713b27aaf94294416c36da5ba2ca071c27806751ce745d67d06775588134a20684019501e23eb4e851109291cca9639cf00ce8cc5892e02f2d80d31feb0e8595d04105e4b8099999428080916be4b92f13f0a73ab7af3b1fa14638188067439881235ff37d59debd177c11ab36da2c8740678a035332a18b67bb402b8af,0xd49715897f80617f30126e25e3ccc440cd7ca4e52f88952a54a8d4a9504110c2a54a6c449a81178970cca9bf30eb9e62e2d2696f5689441751cfe3c4bd9c263f6674d9d0f5e6658e144032892e501a61076361d63d04104972df100ce8a7ab818345cbc7004980dc497048fc10f51759759f4a78d410043a1a0ba880b10246cb,0xd1a80bd4165849f84167e62be8cb69a7fa83a24e9463d11cf40fc1658a8ad9e381d4afc165b25c49e859dbf233fd040ea0dfa12c18e0c34a950b9973ccb2e0806f0940648405aaa1821539d33278c127625c1128df5b7c4b7fd455d4a203240d016a79e63cabcd254a94fcc3ae647b52d73cf310df5127203f2978e73c161502,0xf044a384a22eb2e9ba5d09ca2b00c1cc45c134d24d8357692ed73286e3c4c4a293f4aa6a73ab3a208b2674a25f1299bb7da6f8f406861286129c02b837d8d8758f449e9c97d2bf068600ae0575cf30cd87f4d01a19c741ad7f52950588941175ca755741e762742728ac0d9c2e607e0b89cb041a9b282bcc33306d7f5469bc5,0x1753df23cce767ccafcb62b34c60253c5431ea59b5da3cd01129a1fc32373d8e4ee8bb3d0064829b44a76a6c7f4d3492d457506d51a1d4d74da363820bd444a5a3f2a553557d86663923a2e9f4016a4cb986cd8697e9b04a287ac7a13cbe809913c1594564b4c74d8094900a2eb2e907a4f33b37bcf4bbac6ff0a5410]) (by decide+kernel)
def stopd8_8:=stops 32 [0x28bfbf796413342df429d2242eebfb84a327d148410320e5fd12004fd22085fdfddfbc92fe2968236a13f714062a0ac86bf2842cd1fdfbca2fe58f75040aff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 1111 799 [0xb5784aacbfc49764a191691b8cb64b8955541762ce24eec350b568b558b548594b51a393f896a71b02d4a1605a8c24f524958cbb2d422d3e241908b38d9437ebf2712a62dcb4e8b4d82d321633d4947df3718ce2ec2d2e16248324e5670593b911651b8c4a8aa4f325b2d2a1bf2d26672d222d1e0df011278f2a81e7be464bcb,0x8b6585c64ece0b277e22da371895b54565fe4f52509214970de5b10a2b09c8ca4432d8ea064b2a4a664b648b638b628b618b608b5f95cb5ea32903042f80b02d3e2d762723295712d72125cb65adc58c45277a259622d61faa1dda1a92178e04acab3cc8ce3b25c9232d6a0b5995c2d628c640c2969f06cbef968f1685095754,0x6e10b8cb6f8b688b598ab64443c360df9689096354129f92a39a7e42dba17196db151c8196b115cc93b382c9e088b88dc65a4c7394fc896154b6c8b6ba385a845b5404b3445bc3f5c3bbc352c2f244e257d5d6489259921385f2d92e981632da60b689b490302d422d222d0e12ba27a8ce3b25e92327b90d97df07650b678b66,0x92ecb198abe8a2289e28b868b858b848b8388bb88ba87ec877984b4a8b4582e0a12d2a1a63950e147794b818b518b808b7f89d9c293c31b0b7e86a78b7daa33bb2df212dee29dde5bd42cb7982de27616ef3d525bb45bac16a346567235f485b545aec5ba45b9c538c73df22e6363bc435342f2c233c3f2dca2dc612ce12caa9,0x348196bd1604939534b382c9e388bc8d8ef50d530ace72a6912dea972d16ed1554886202ca71aa212fe9b9244b689ea338ecb7c88cb958365f7c28ecb9488cb9382e4a6a24b758ab646d4912e468e1394e1b17ef88bcd12f4fc4b5ab1c29721171f171d171b1719171704e5b7c5b6c5b4c5ad4171517131711170f4d525a8c3d,0xba0858528e924f90a3ef9b8c12a892ac926a9232e2e2c692dc92e7e2d962d5e24290d97df29f1f8173d09757ba82c9a64b988b968b938b79a384e5cec5ce453b2ee3c2d862d820304a96427264922f613df3622be5f8973461cb9b85bb2de22dae2d7e2b49110f0d837e5c9225c558f0b9a8aaa42e66165cc4172516ef05cbd5,0xc5c145bec5b8c58e4513c5d645d5c175504b443f740e41025d4c5d451ca2e42e9e67d44d2405c65cdc5cccee5a945a5c5c645bd559c85b8416dd47c2d9e2d9a0b63838e0592d4a9624b4b88be877b813faf12f212ee9ae6a33bb165be45d34174b1749174706fdf2e8a2e869aa63825a9e4af65d96d916c500b12df1fc6dc104,0xc0bd18bd08bcf8bce8bcbb5c2f362f3237cbcc8bcb8b838b7e8b1d82f2a01fbe19e52f262f2203f15ee127285df25a920d6785e3c5e345e2c5e245e1c6f2f0a2f062f022efe7d24bb4a8b92dca2d8b80c703e05df45dec5de45ddc17751773009771176f176d176b175d1769175b17671765176305d845d7cfa4975f05d745d6,0xd3496a49cecf2f9a2f962f922f8e0be28be18be0abf2f822e1a36ef09e68bda822fe29c2eb22eaeb5244bd86bc928d8f252f7e2f7a19e376c2510bdd80fed490bdc8bdb8d72e162f6a10bbe59e579258f25ecc5ec407e339c3394440433cbd78b5242f5a2f562f520bd399e2f640bd71b1fca2e1202f2a110bd280baa87ea40f,0xbfb82fea272fe62fe22fde2fda2fb22fae0b51a32bf0df1c8605ad81f498e4e325fac5fa45f9c5f941459e1fc71de0b0bf18bec89cace0b279e3625e5c5d7419c45a9233eb97e1097df14eef2fba165f6c4a925f5c5f645f5c31cd72302363bf45da45d6c25fc25f4219bd5e494b1e4bea8be98be88be78a36459e1f8]) (by decide+kernel)
def stopd8_9:=stops 32 [0x3df6ff7df6459036cfef7dbfdf7d016422d01a940f15fc474b2fae120a347095846aa1246ae20a420819072fe890027e910620844c7f9228f7]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1313 3068 [0x9ee9e89850867700ef0803643bf3cc59e1f80c6c00bf04e060147002a401a51516543ae657327a9b498903f167a7e4bc16ba26f6380abd1c015a12a2ca1d7327d27d101de1006c877e799381b77c6787f1bb57a260c19d51ca8d730af40df8b741d9c72a04bb330cca1e8b5ee8123f845a5d13020339b3cc030a1029a2b263cc,0xfd2678510dff3a2624079c050cf61006c8077810ae74e1d406cb3cc40778b6867a22bfa037cbfb4e5849380d92112b2cbfd31f48c6e89ce2aed76be9d9647f3877f82880d964ef5e8987019747033c82a2c0ccc9e5a574802542018462ec7019e82700e381005480f3cc59e1fc715ea2545d38799505deaa3ea3e881b178d555,0x380e5565f4cc6a1d41a098d9db71a535d45dcc29f32755d79d8bd03be8bd2f245807ecf08fe9fc248f016640491f2263408c419fc0eeb9e619359b9d1e819914eef04c6cf30406acb48f4a755766763302429c9c0bf57ece91fd600fd9fd7a424898b020f067d67999e79c7045b7407c9b74a5bc950f9816419bd1004c86c591,0x532ebaec7ed9ee2e825b62ef7e9b3275c827f5f7cc8fed13d256c89910263068314eef041e4fd018a9dda82501522d44304622dda99d3d49c0fd9f98263471dd4cca879db4ef44bd5bd63d8fd08c580ff6ff2723c0c48c9412263c080c1a0453bbc118adb5cc1078d742940fd9f1c101b2ad380ef559a080c0ae19412701522d,0x866a07f519e44c84f49502c663802a41de8032400e537ed7e84e01a51cbbf7a098478c865b25eff9e9e47f98782872286ab85ef85af84ca8343930054e0c9b994eef01d6a9b4df7c77d74a080d8fa083cd7af7b97bbfa14e5cbdf1d3724e8921a48e925a49b900fd9e57c9612264c09841a1411fae64d0eb8dd698ea7ef7e81b,0x3eaae90fb33a3d7bffbd7a75c8b25649e929a4aa92f64be9133201d60d1629dde098443a083c63e820305281fb3e3851bfca818aea43407582abd4bf525d37d19f5a760764f44a818d56ee8ec704594eaf51a892e56dd5509a1e7039eae47fa8783828b0df5132e01520d12001b20077801d6032a1b51b6fa5ce95eaee8b49d3,0xd1ed6011b006245b25c4de081bb09446ab40d275df49093c249a90af90c298e01bb0098400a95eedfe9fe8b3c3fa806ed1c2dd2fd5dd77d8fd2d0e96c774f48490a2025f155d9a527109ee247fb878486ac85f085899b068d00eb0ab825f2b0054bda21bbe944062aa50a01470071c1388d4197adb00758404be57cca6810e9,0xa713869b555ca80d501d4a584ab75a57a00af0885f364d8f1109a5069913ab2ff00838300728292e1bcb7550f0dc781a5d51cf319e24b86b802e5505d45f88d7f1a413462a0d4e767cf303f35e1a023d4719cb5179898786f5c02d20d2e0de543f9e6031b02f5005791f63f707424244124c427b891ff21e161c8ea716c2133a,0xaf082013d0501b3827006a84bf50192005482ab6b9e79abd406a80c10be151654a97d24e00d52b8d44972dd57e95fe5df99ce4b59cd693994faf23fec3c54356c2f9409ab069f00af470a04f5516cda93b38505d7d59363c4c26a41a745409e8a80d50041ccd2da6da4fa6fa00af02013d0b38367540332ae631cd736356489,0xa0bafe726c78d84d983538a80db150c015e51d35a55f59f5df4020e0401b619c2e66748066558e59726c5eb89b101a95501b6031274100578a69ca8eb0eb8e8041c155ea5a959c1764cfd926c78c84d783518565fe00af0031414970de5b8f2b6dae36a351e6fb6a66c88035404f59e79fcfc923ff43c5c35742f9c09ad06a10,0x478cda951a80b36a7148800db661ead3fcc90010f1f0d610beb026dc1aac041d980324011b542a085f2a6e49387004d2925b25cd4a7f591ffe1e3a1abe17d204da8354938e1406daa2d5b527670]) (by decide+kernel)
def stopd8_10:=stops 32 [0xc410898a2fef7dbfdf7d614470a067afef7dbfdf7cc14468615039d0b9d02bc8a172a0521040c8397f448013f488217f7f77ef28bf866a662cbf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1361 3206 [0x185f684df84de8a1ac433899bb19b919b719b50b33663362126e437ae00f9080df0666c663465b465345389bf5f809fc01bf225266bc19ad0b3356028613352110f0deb89bb06af1985197b194119350052c00ef0264741bc56052c669c5334a33462b382e939ed24d8f2109b906ad0050c19830664fc64cc00d9192d1cf52ff,0xe0679c679402892c32e0cca93494f672400c09c101bf47035aadccf18cf08cef8cee8133b633b2335276668c0a24662465f4651464dc018513724e4992f192315037e3f24ceb8cea8ce981779416728d25221acc19d119cf19cd14126a433963620d2672453bbcce38599c519c33b0ce081448cdf8cde89a926e4ece4479186b,0xde2b0f0902860cf98a67c4267a4670450a0ba467b29363c940271c1aec1db2052c199d0665bc654c00d90ace7020c8bfccf78337e138a270d7219c125e4cd88365d728109470332a21653880610095010f4261ed22085327a33da33d60cf481888cde8365d71aca1386270d6e02021016613ca4cc78ca78594e32f4fc07ee0b,0x4139993195b008c434f8fc07f6005abd8843b19ff14d00867d7036a33fe1667d467c467bc67ac67144dcc666c467f5d948f2701bd7139a139603320d7e024e0cd58334a7665fc65dc6564655c64e41820f1372c7a67ec67e5185fabe0d5d5033233ee1667d4670c221e1bd713920d7a8e0143199f199119711955003bc140132,0x2664d098d088d0780deb9a0d1a0b01b500ff066b419a747ccc08cbc8cb08caf8c9d8304c626e40c793e913faf0762a81b50931265e425f3412327a29a071189d101b0c045400e91995195d0080c36f8fe0403003243aece019909ae6fd92fa2014b0050c01b51a011a050533ca0d8eb939a0309cf01b04035c00ab0046c0802a,0x33b22364d94e09a3d1a3b06f94412776209d702d91a39006c957f4e7381491a371a351a331a311a2f1a2d1a2b1a291b0fc8d937cd0fabf105b200f0d138d128d118d1084343e10d0e8d0d8d0c8d0b8683a31d1e0df2bf02098d038599ff19f719f33b99e719c713729f4f6523ca42754274c06d41b1433eb819919ff0b27342a,0x440334e634e20d2b8d1484018634de8cd3684dfafc028e034d633b6339623253697634e03e400df00571a691a671196bf27a7019e0d9600ae0d328d318d308d2f8d2e8d2d8d2c8d2bbdf4da59e4649a4d052bf37c03c34aa34a634a2349e8c349aafc97007c801be0d258d248d238d2285ffa3d2a4afcd2189fc37c3482347e,0x5e3456344627f0406f8d488407c8d478a776025b0077c6a346a2d19a891a874709cd42a9cd418cee88b91615f9beb04b81328cd2126a0469fc276d3f86cf0028cae69ec030c69f469ec69e469dc1a731a7114a4bc9172696c693c68b468853f9a75099b1083d84900d46392d4e2d9c27641b35ac018600e28034a2d92e98258f,0xb13f92f22c01465713552125cb66a9caf4abf2dfcca13474d1f38a4f5d240443cac359c2fd42c379aa509df06d34fe1aa306a8421a8d1a8b06a7c6a746a146a0c677c673466cc4548a6b22094d4d8d4c8d4b8d4abaf9201e11c9a116d2352613ba9fc0a1b4408028c5017a0d3e80618d3c93d94d66325a48a934ba34b234a234,0x6b7c06b046b746aec6b6c6b641ad7086b546abc6b4c6aac266d44b4a7b200a300bd1ad11acf1acd1acb6273d6c90130f2d0e4f0d690bf70b6b1ac909e106d54fe51bfcd638a2acd62805e8280d6c1a7701470028c219abf13802d401411ac31ac11abf1abd1abb1ab91ab71ab52b9ab300a3006340802a4139ab11aaf1aad1aa,0x68c90afcdf13ca01860db20405b8d748d73834fa34f634f20ca9e4a69269ed3f92b244c9a631a531a351a2500c30206bdc226bd46bcd1c102bb5764a367ac9202a8c116278c051c1b5c0c703a7564fe69dc2c08b8d78a3038e35de1135da065cd75ad8051c01e09ae91ae7069dc2c34be3462127f35ca8cd7184dfafc281ae10,0xd6b0bf90b6f09e906dd271c11360636020d878d868cf18ce88cdb88891339135f60d7c812f572405c26c2c6c246c1c6c14394422db4279c030c050db6063819405b93b94ce6334fa9fcd3c89492224d328d308d2a8d1b8d198d13801868e1b031b0114eec12d80ef835fe35fa35f635f233c2339e22653490a7275725be993e,0xe4200df0ef2336521ade10dfafc4f68a1b84002b41af91aab0b35060c939dfd1364e0dbbf1c364a362e0d91836428e266ec4a4a7726c4c6c7d1c016ec467a9920361e62363a36360c72a86b685fd85b884f5836f80618d8c8d8b80316005a8d8a8d898d8880186337225653c909c03120dbd993a7129eaa480c87978b64b8e53,0x6d146d0c1b4102ed1b3f12522ff427bc50dc605736260d7d8d57859a8506249486c5e203e4200df0ef23367a137ebf013f89fc809367609cd9c8d9b8d7288cd9a8d998d988d958cde8afc37c72ba380eac01890051c00a9470d88830d568585197a7e1b2f1b2d1b2b1272203]) (by decide+kernel)
def stopd8_11:=stops 32 [0x7df1881728406845242029d3f8a57c82fefbe197f448013f7f77df10bf8bfa06597e9922bee26b48d565fc62ee5c2847e990290820641cbfa24009fa428ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1122 3416 [0x20264e7a015c023b003e414daa8da98da88da7807c836820d988f3d16191062b9a327189d6e7e092386203a1e6606b88a2dd42513e203d20286e50037c1b2106c346bf46bcc1ad7569a57a189380d92c12228fa0f3b9eab00f48369a3696367ef3d05b98023182710f633692368e137ebf032a2c27100c2012a0a01470063414,0x6d946d8c27d4077c1ba4056e24db08daf8d8b83602a85fa18b046256a48fe9e077c6d74025b3b369e36963666f5d36b609d374a7120420dfafc6de3998500a380282030107855f2fe336b236ae18e79e8b0c9448ae71891d901f0938827cc08ec50dce1006f807c829b231b151b0f1aff1af51ad9569a57a7fa24e03bcb04888,0xe6c0c6bdd998e86063d06482632b7227f5e096c15d81df1b6714e4e57e6f9b771b75025b0dfc9b731b711b6f1b531b4d1b3502c8e38092e2dc36320ca8b010186df1fdd9403be0db689c35c6a7137ebf0309c03168c0a3a3880df1b6b1407c8db4836ce04b636ce36ba8cdab8da8829c9cda18d96b5f55b91615f9be47143cd4,0x300e5004446e6c6e6d1e1b991b9706018b1b951b95081b77c8e7879e8dc38dbd8dc98dc8850083788dc7801761239a363cec27fc1bbc065b0dc6811bfe6e2c19b891b87089683c77c97966e141b831b81009b7f1ce536fa36f62d881809fd06de52cdb78db3a336b236aa368a365edbdfbd57660e9f9a481184fb812d8375823,0x2fcacc93889bb9032e6edd6e30316375e8f0dda8dd98dd88372a23aa1e86371236fa140a10dea00888dd783007284dca836efc70a203246eb402d4874c786eb487486eac089c6ea4019ba713f9b29002fcad49b292b524e0089d494e392186e941ba34b9ba15b373ef9248e988e8882487a0879f86b9860584379b9d0a0306f,0x64221e1b0bfe6dfc28341bf4025fe537960115626ecc6e5c00bb0891dd1b1e921371639ca282c1bec1bb10891db1b1e8e14120df20de48272d9406386f1c06ef46eec1bc509bc301bb109bc11bbf02b3231ca4671b90c8ec88eb882587a2846ba860689c50380c580437b838bb2ab280c31b25140648405a8dde8ddd8312cfe2,0x137863752005d8448f18d8f4f1456739450a83828270df684df58016637d237ce0cdf28a6f8df1c91e1104f0f4d0a1307032615de6f846f7ca9c8b37ba0337b637b237822b3826f5c477c6c7a585088380837aa0de980de880a139b2b2ad25020200598a6f3c6efc6e9c1b177c1618d770c0f092f4fc507837f8de680a6ed46e,0xe4d9695590de68de58a7014700c70046ef46ebc6e6d04c8047c6e3c2060b8c6ffc6ff5f1491e510510f510d790c151b8d1b8514dfd850d838580888033e10f04dc78a035c00ab066fe46eec87486c5df0a253e3f0dfb8a2864987091bf506fcc2c337a200848de28dd58443c3617fc0132142e0e0e8f0df88033e37de01108da,0x4709c7094708c7084707c70741c1b1c1900611c191c171be31bd70705402fde929f5f14fc59c131c1109440488389a5e01e1bf506cbcaa489bc7003843f0c91e710530f530d7b0c173b8a1f070f2601111c0f0030c5128115003a418060c466eb425be3f8a1d01c3420111019c0d0bbe6fd821c0b070251e1bf314df78380e54,0xebe2718c7184717c7174716c7164715c71547fce298e28804a8e288df28dab9c4100b07ac84058e14460e2a2853ebe2ce278e2684a21c4b09f82c701c491c4707114710c14e20840488a227e34845387e387ab62497800b30040426be308470ec70e470dc70d470cc70c41c2f1c2d62d2094382a1297ce158dc4fc0e0b85e70a,0xae71f471eca0c89c79071dc091c71a4501670a705c47b46c7ad8513838c82f9c751c731c711c6f09c6d071ac086071a4146382f363afc8a250871701012b880b30719c71940632f4fc07ee0be0]) (by decide+kernel)
def stopd8_12:=stops 32 [0x224fdedc027efeefbe917f0d340b3189fb50862351105f5045d7f14d18beb479033d2a08469c20a5fdf7c82065fdf7c72fe893f7b7005fbfb8848ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1376 3636 [0x4cc24e00b31c951c93179304487244723c1c8d0b3916102022871dd5032709c914092269a7a8a4a02cc36d139c55a7e82c3261223e220ae1ebe1cb206be860c8a2de4202cc28ac04cd1c0e3a01a1c890721c721438d147498388f7882a87ae8514930e36285f2887820939c831c81071fd1ca81c70a009500184094131110f04,0xe5b816729c1d4427a7102fd5fd927e99125e9f8a31261c8c272d472cc5dcbff272c472bc72b472ac1ca91ca71c7f01091c7f137a4f1ca711a688026418248b261a20b6d7c10517811a80a1c84200b3010101c7700bb034394a39463942393e393a39363932392e0b694e9fea7eecb3f54864c2c47cc41643d8402cc28b41c7c0,0x9d239ce39ca39c639760e4c8339c239be169f8cbe3f1a797ce6e851a8dc393803c39b639b239ae7ce4e6a8e698439a2399e399a39960392397e397a39520e4b8e4581276541989e6a390e648e638b1c0386a694e9fea7e930f11f5105d0f631cc51cc306396c35fc308c2dec28cc1c9404940d0e609f498ce5f8e5e8e5d8e5c8,0x8a1c85018313931348804dc32d4dd262223ee20be1eca1b02184a114720e56039257005798f96225db90440928e5f8e5e839fa39f61139f239ee3715739ea39e639e22339de397e397a0e4d83390a163f96fe092501428dc6e1ca4ae00af0051c00a904e0673b473ac32f4fc63c0166008095c0a38270054802aa00e48023e03,0x2fe48ce8b8e8a8e808e7f8e6981572f9d13064e74442c0928e698395e393e01ea391e390e3902390e38f285d93d0a72cb4a74ff53748fd87b3813f978a410a3d0117072f003840d4ce4bc974e4e878e778e568b5104febc51d930e5a3a1a3a1600928459465e9f87424512f89638741c7414740cedc9d011cff1cab14e4e8e46,0xa1539ce10b3a4613f3a4225f2d1374be747c06e003d51c3a1e39e239ca39c6063820301094e8789c40aaad490c028e3024e588392201ea0e4081a045d3fa634a853134c4f20622852069474744e00f53bc167669fa64a0388fe88fc883087b48110e8da5ce8cad83974360c309c2df4290c28fc045c1cc41c01ea7671e553a26,0x4a7025c193a263a0e3a0629cd91cb31ca500e31c931c891c831c891c7b42ec9ed3bb4a74ff527490087b6852485228be1ccc155c08b8e898092839b2646459d2d0614e4e27f2f3a563a522f82749c7494604918735c728d1c86a5e81b8802a47148b008b8e75865e9f800b3004045028e88a61990bee04b832745c74541cd51c,0x3a4739c736c730472d41c9508720c71f40d193d9fd27649e966e625989a6a5904c167669fa64a048989890188ff883187b787b5872f86c2861485bf85258523839a8be00e3012109cdb1cc114e9e805797f96224535901527065c291a96433a7603123a722766e43a6e3a6a973a66b674c46f3a5e2f82048471f471ed53a4e3a,0xba8eb38ea98ea08018a3ae63ae23ade3ada50f04128073d4713ad66735f3ad23ace125c05e00cb1d651d631d611d5f02067574756c0b2412052b83ab204eab8e76713f3aaa3aa605e74fc026d05573aa23a9e3a9a16752c1d4902751d470a8786c5e29541cf41bc3a8a0f80fdc750c75040b9d3f003151e26b273d4741473cc7,0x8ecf8ece8ecd84ecc80e78ecb80a28eca9da4fe4dc802fd11493731149380514073d824ecb3f44940f0764c1d914b9d8f5b3b1a2632262e241620de20da1eea1b0e185a10de762c296c1d0403140ab80e10761d0d48762419d871d850b3b060ec080a28ebf86382f3675f475ec2964073f1d7901cf075dc0514ed00a08eba8e,0x5fa2292700b29de093b2cfd1250444c6c483441cc41c408876f52e76ed6ca362430bc2297c1bcedc80a0a381d141ced98edb8eda815701c20ed98e391676c41876bc059476b4206c5e2974295476ac07431da93b0ed380b2aacd3aea00628eba8eb48eaa8ea1802828e0145145d4901d66ea40548ed2833b36047524ed18ed,0x43d0994fa2053c777c7774776c2ceec829dd7098786f9e298c1d2400bb0040476a475e409d5706f1594eea83ba6162202ec0193b382c0c9078d8f770a6107470053c00b31da71d771d6b1ce75145fe01651dc91dc71dd11dcf1dcd1dcb031c115894ee48ee380a3867f3364d990c13b8a13b8602ca3b823b7e06bb42229127f1,0x90a8d8f7d0d8f0c3300a6b075110ba02ec00b31dc31d970ace7020c803da3649263a242620ee1ef614d20e9e13bae28cd0ed68ebf8eb68eaf83a8e4c48dd29de7082ef1672422363de43634299c21d3410d4877951c59a021dc14de9de301de14719a04dcc3f2020d8b0c310a65143a5983c100848031676fc76542018402540,0xefe8efd8efc859df71de1088786f9e29bc1d542202ec014f00404771476641401320de2b108da029e0efa8ef98ef88ef783649f9e43263e242e20f21efe053683a98a77b402ec02cc0d669daf1d811d6f1d610752407b4277ac1de90b1281d55a4d4c3d24e00bb3382c0c]) (by decide+kernel)
def stopd8_13:=stops 32 [0x707044a35b906d5064c727f148410320e44814841031001c8fdf7c82065fc72be8900244fda14f488d724af14663489fdf7c52105fdf7c320e18ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1363 3749 [0xcd1db71db51d851d83683201111bf275c4758c5408f84017600a795c0f058f048f0183bde0cf0382737a459b05fb748504c047c781429cc6e1d64035c00ab2b93f8200a904e773c772c767c767434f8fc41fd8008f84f01801c2059df707bfa278040bcd8a71143ab80938eec83024a37f5ea93b368cff4eff8a17eaf8357553,0xba53c423c3e3be6128a771b875d2b88047c06139e1d0b105e6cdc022a007495c03920ee8a33b463b421636f8fe0403003246e01470200eb009e1b1e19021e0b00e11e091df909df11de909e171e1550f2784c82cd132200f109e111e0f13211219107b0f810d910c3909e0d0a75075b011f1ddb1dd32b93fa932a7cd0f3a0c9d,0x1deb0a0d3454885053a2646243620fa1f061b26187628a7b076114408f8f058f04868893c6a3c663c623c5e13c5a288777c0a7477541dc91db31d8768320675cc7594ef501c27fd3c563c523c4e3c3e3c163c123bf63877cf9295614f203af8305809e2502f36788c00e10803fc77741f0e9dc73d73214e832513faf0762aa72,0x328f24833bca3124031a04015209d0494166869a1e44013282862791c24b96cf228993890f883f87c386ca861e8586f3c8615060ece02360c021200c1a385004a8403083c82115024c3b284c4900e28c3c2940e38278fc78f45034200ca2a07824b814a020109078ec78e4062c14fe4cf1b828095478200614785281dfd09df5,0xa1f1229c9c54483b68f2c8f2480166159cfac1280821e5b09e59145c642d09342c82ec558500648016a10ca01470071c527076086488442042365c30fc2c443cae973caab60a8701c5076b078e0601830510030804a84542930ed201008d843c2944b7f9e530ab3ca204ca0c01923c9e005a8a041cec4c7043c9e13c9a0f2581,0x20f3184547930ee6128a4022250f0a500c18f2f90396c66839c4a42709968912884487c5873086cc862385c1854683b8933c9a00838024a2879842797c53bc234f4278e53818b2656210e00ca041516046e02876f08181090939e5b137c8792c2b74d3810169e8510a02642c0328046e008483cba00848118f04126522446210,0xdee3ea032d84d0138849e71053cde3cda26662456211e1f1e159ce398c367431442e1c2a541de5ac0f3084f2e85029a0a4428319132f1227108b0f8d0d9b0c4908a9307770183049721e4f0881c966ec7820319021809e6b1e697b29a4f338f328443ccdd0115224c3baa43c0c4030804a8442b24430084803068e14012a100c,0x2e9ff33f4888064cdc48bc424c3e4c3684315420a99077d01cb00e9002ac79fc21897c9e8904e227a1c0f39e852b00e584f418f4084f3f807484a1e7f14f398301ae13cfa09ee4273be23bde3bd2b9d2c650099fe4a02ac279ec2738ab3cf200c99a8916884887c886cf86298580ab1e771e750a97077b016d1e73003a401275,0xa31ea100ff1e9f081151e9d0797c77dd53b57a35d33c4956e90f4d8f4c8f4b89c329ae01213204a00991e950e670c6100870a9d024107815b8181271e8b003fc77d477ac7f4b5f33ece1f24ce448c442543e543994368c315c2e242a6c1dfc00ab07a4c4e7a447a3c2b39cf46b58dfe14a7a2c1e7f14a04541e5d1df35aedbee,0x442909d0006f0c650b154204860287855b803a40454501ae3d62281271e9d3b12e93d7209c44101323d6e00de01218022a13d62022a0f5a807f8f598f5a8f598f588f528f518f508f578272909cefc8af93f66779113d5a1004c83709099e884d829e318c2c379eab0a9f01f107832bcf548f538015601ae3d3e13d3a29ea51e,0x3157ca0fe7a54191fa7b4453d9e0d9ecd0c607b2c0aa501e2c5fa67afc7af47aec7ad47acc7a7c77f477ed4ba5749f92d6cceb386c8653644cfc427c39a4319d6f154603fe0f0e8f8203fc049c7a7c2035c7ad47acc1ec94df21ec71ec513888202647b0d6f1379ec101ff003fc53d7e3d7a3d763d620f4e83cc2a7d06769dbe,0x5f8022e35d3d320f3783cda03c0205ca5aa9c2e70c9077f9f2537c189ee7092e5b3dca2682246a214a1f2e1cde1b5605c985c7855480d283c880092a2f4a7b8c0664020f14273dbe3dc23d2e0e2f48cf6f840bf57cf6c8f6686d485c88553930f1e3dba2df0043a374f6d8f6c842c781e346b048e385f9ed71ed52be53da6296,0x4701ff8f7783de616079c4019f724ece0b03246e363e6436bc2ab41e542b2ff008382f8050400bf0525c3796cf788f778167a6c1c4e919edf07b6c6c6d685ca8555930f26024e3dda0092a274310332041e8c0d28f6f8a17eaf83571eeb2620822b0a253c022fc7853dc23dd20c9daa9028e00]) (by decide+kernel)
def stopd8_14:=stops 32 [0x100cf46831d0565040d100503ec8833aa7fc09d93f7ef147fbef86208d4e40db4a8191af081aa85c6834a4183cd7f6b11fafdefbe197f146fbf78e20ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 1209 3962 [0x5425a47982cfa1d6c79d026a404a4923a73a0c80bd68817eaf95b514e309343123f10b10f9b14f8ff3156e15664c3cd803ae61d2809d064868923b10ad4639c436cc32e42e5c2ac41e649804b45ba958751f906d8865b80f2ed64d2812500c906718d4100eb8761a3b21a0c82eda48e4429c52df1fd3155e2dc025acc55f2fe3,0xc973d004642e2665137d441046d44105b516d731d69dea4ecfe8eae824b6799352d1cbdf3ad4999502cee09a3885a81197e00f008c8f75a787a12bea7fb9c7e80752a0db70cbd16a1e7c9952a099e6043453affa57e95cf4a9ce8b9d3249749f4d74b5780dde79923d10af19e9ee839cc36d432ec2e655156a025a0f3a0e0127,0x894f248205d4a91f81ef54a7ab9af65d175004980dc01ae0055848fc89d8aa88aa78b4fa802d46e200ab0035c73ab950a790c114ed14eb09f61dcc592d1280b554079e31d37157a8ff3116dbe0dd7e66baabbdbb9e653cb612563c216e2d3c63f10a430c0ba80093002d41e854f11a6d157de3d37fbe95529f4b632fd4d573b2,0x2d55005494745628dc3d8a38ce0b5c4d1723aadcf0322b1bfc0300aa89fc01ca2b382ca0c89228d8fa10dbf16c9715860f5e2ace5416baaefa13d4bd937e901ae00558031a2d960088803bedd24365fa36f4253e3f04bd1582f61eb4579eb4fa8b47f06a7f351d6ddd7d21273365bcb8126d8e124308b3fd41d03de157e2818,0x19408d8b3fd380a96c121442cb8bb6018d0569cabbf387d26eb9263cf11247a83a3704018d2ee8ac907b5002ac00d704e01114eb20601df11f94ff79abe2930bb50a2cd87ba4eb3a2b1c6e1ecc035c00ab2b802a5914a01280c8b1a7c7e03fb002d46e200ab0035d9ab84fbe4ee52accab53b4cc0eeaf2cd17523fa94fb686fa,0x455d2492217611b8a198a171d159e10f76b7008684096b0f4a85b2d9c6200e900454ae1e773a462c7f2df2cf60a0e808697f45668a1ee4500ca34f8fcdc63822b51a48ed5e90324d486ac99d2b44bab216b49c6c820bbcb3c8a0d89a48923885c87d181b861173a162b2c06341edc146ff2a08aeb4e574e4028e27f9b24109ca,0x317cf2121ee9fe8a7a059f4134d10c5053c6648586f73d15aa03b60f8257d61a44481bb227fa2ee8371c331c2ddf43df93005a8a00ff1503ae86bb61a44487cdc9677d933d3764b174f2922c13faf26962496217a1f4a73d77d15a615a203de83009681751a7c7f5005a932951a86d03ae4690b224f48cb782901e46405ce0df,0xdcf02b640b6d500f8e1fc39ce05251feb4bfd7dccddbe0d1fca0b6c020c704a95d8ebf055d5196f83f8b34074819a4fe8fb49f4b74df4d897826309e4640ff5474e717f587403269e249a218e1f4e1b92199616e7aeba2b5c1f0c0644035d50156280ab0b3408a841680ff134169359b23b3fb7bbed27d2dd37d2a035c6bcbbf,0x78fee8340c8361a47bee3825b85b2c084f516434d8045400e93b2d8a10f90595b7ca8fe04030032518051c3997ef5e896125f4aef2af18ccd006f094a460fe0ba80f707c9006f53cb755fe9dcf30682c1fedf0106382ca8fe4b8045400e93b256a0a7884a3fd401928cb7c73f6ede91f254496d2b7c818ec2c72df0b5116ae08,0x40f1cad0724b4975dd3923052146df1fe3018e15df52ffe8c70b4eac2803ac00a901432939405f840e282764b590eb96124a22404ba08b414814714eef2d020a1189a88928886487d48a5125c6d82515ba038e0f9a2a2ec300c1b9d90404065ee48c4b7c7f15b610f967]) (by decide+kernel)
def stopd8_15:=stops 13 [0x1a099148d3c4261412f14bfb5d0fd7ef7df14411a08f20ff]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 503 4082 [0xb6e29de26a624ae21a21f5a15ce15c603e98305a0030dbe3fa0010032414cf44ffda7793fea2d9a13faf4f6f4a7ffd1c67078e3ffa3ff62bd17dfabe4c7922b1bfc03005780316005f8ace0b284a24a6363eac5b25c57083e88ffc974923008a801d200c1b44923010184b7c7f15be10f9e078e672bdefd3fee0a01c71537ec1,0x9f805741f85ac97500e900d817403200708a49c95b90374c335421f5dac4c743fd6669b96bf500b8a4a4856c977cf35215d9259125510cf0faf1473c86e8866985d0857283ea84021a31d33d402ae5650099008900790068a802c075c36e019ffd1ff91ff316cf1fe93b63bdd4012400e400a31d33d25644e395ee48ee799912,0x48f42a02f202f2027201f0806c00624510078b79b5204354506389f21b2405a40568e261f84253d0149013844f839f86bca803448c9b7200ff14124b635e80942023049740aed08084269f23f0da01f1af100c8011f8a200112e85649bce195ba438de6ec9e4e4ba28b62e802c4949b931c4ddb3ca4974304d5c434c39fc335d,0x403a4c0b1c14026400623de7d1104560624e6c49c125f280c34c721cfe25f55a40548272e9a23e42aa42ae40d8938247ae4ba66ea9e4642e9a8e3bcadd8a7b8326b224be21ae1f6a14066125cb680c43a143a0c336c0ba70af1018907e50804400e11b322096d774f1d2063c4849b3375cf252504febc740866c8577843f1b9f,0x238102c0b02a64078f915897f80617c9fc018a270ace0b0324c2363edc337c5b25c57a83f4900a88e91dcba2790901fe406a0c01c21dc412db369e3640c784743866e813faf15e603f38305a02f0062480bc20291b]) (by decide+kernel)
def stop_d_8:=((((stopd8_0++stopd8_1)++(stopd8_2++stopd8_3))++((stopd8_4++stopd8_5)++(stopd8_6++stopd8_7)))++(((stopd8_8++stopd8_9)++(stopd8_10++stopd8_11))++((stopd8_12++stopd8_13)++(stopd8_14++stopd8_15))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 stopl8_3)) (LA (LA stopl8_4 stopl8_5) (LA stopl8_6 stopl8_7))) (LA (LA (LA stopl8_8 stopl8_9) (LA stopl8_10 stopl8_11)) (LA (LA stopl8_12 stopl8_13) (LA stopl8_14 stopl8_15))))
def stop_x_8:=toC256 stop_d_8
def stop_d_9:=stops 28 [0x28100180e3fa20007e900c0202605016048281a004e8a4020c340681c0c0501303e1e8fe10027d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nx:=stop_x_8) (stoph 1153 618 [0x3cf357992f982e3df3bfb6e3cae7996bcf9e64e22f247a49eb872451244139e65b13ee4976fe6b9e6573cf3cc27e7992f6e3851cf32ff0cf32d4af3abcf3cf3b74d1174a8d34cbd73cccf327a8fac8f6cabcf325ed8bc795cf32af44e79e7993f3cf30731989ae62e57a6f8f2b9e655bb9cf3cf310f2a563c97579e79e76d7d9,0x6949412ff15e799525e4c92d73ccae79e7984f25f3ced94b48d3d20c704cc6b9e6579d5e79e79e74d0a854cc6132e6654cc3ae79ab25f3ced8b963cae7995e7579e79e64ba11d32e4937c933ce65bcca92f2bce79e79e79e60b92524b924a92af325eb990a4db0a25fe1988573ccaf3abcf3cf3cf9a153274f7d978be73cf3cf,0x2e6b744c799e79e6099e70db7265b52a2679836b4916e79f37da43a635387ca6eb8ecfed9e952b2f5b75d1df5d24a4a092c24c0935e4e29ccf2942e6d898f2b9e65a973b6e375a4f5cecc9a8961cd6ea92e79e634bce75bcd44b866e59b69deb4ebeed1ee3efbe913254c9812089597adb0db93d26ad98f332a542e61e7992e8,0x54cf331d33d35d79d7bdb3db5d04c9dedd23649792aa4bc93524e293ce502946652594da54f9bc24d5e74a9cf3cf3cf3bfe66f677712961d63d3397adbadc131e573cc6a35cf347d49d81d130692caedcef3efde921251497526449d127fc93a3929acdef3814d44be66b824e1139e79e798def25fa63b724b4e88d4197adb17,0x1ee4f24ba19b6ed6ff73cf3cf333101b8b48b73ce9b6dc69feb8edbeeee9c74ecf254acbd6dd48092464a892ce4c5935e4ed93f650f9476534950655195aa70f98f33cca96a0ad2d36b993ecfe93e632358e6513530993039a9736bdcf2f4c026a2181c90324c4865ac98f26ec9db286ca492089597adb13f95626f898f2b9e6,0x3c93720260c9b1227aca0f28eca5b2a04a9b2b24ae52c0cb353a048c72ff391933d97bdcfbf73abd2e7b29ba9fa35065eb6ccea4b1e573cf31cc6b99ae9beb0ebaef6e89d34949f92c24c7934a4e493da50c947253c954e49d7096267309d6a6a26a335e9275a932d931d33dced7732324c96557446a0cbd6d8c5335c9e63821,0x92933e4e39102945652a94ee444acbd6d86a5cab32b5cafd2c64b4b3b9ce79c34b758f60769f76f48f928e4b9937a4fd949654895b246266d3968a559b74eed2679ee52ad27d29d5dd5fd7bda1dd5d2324a092da4c6936e4e993ea50c948a532951655295a65779daa586967e6d898f33cca950f690e91eaaeabebde92fb97a4,0x99ab353397adbafbb25e426a3cbcd4109bedc9b4101bc8c8b73cf1bade69ae87ba664a4d4a09ae673aa7aabb13b53b57b9fa40c94725bc9f04f95254acbd6dd4ca936a4ee93fa50d9482535951a558959a578962e7365e5b09e8e63c3688d56d7318e5fe14dfa6a3e3ce72d35a047a7fae7aebb73bdba4c49593b7b9e65bcc73,0x21a4a0930a4d69013f6511914c2543956256995ee589966e5ae96f25d59ea246397f9ebc9d34aae9e5497e98ee65c4e659488d4197adb33e824b1e573e6fb50750f54f45bd18758f5f76c76cf74f7e749692e24cc90438e4f3941e517949a539953a55f95c657f96465a496ca5cb9f9e4f5e7c19efe79bede6e50750f7321e6b,0x4790d96d34bf4c7557467d1bf423f64771779f4]) stop_cfg stop_l_8 rfl (by decide+kernel)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 23 618 [0x23cae799533cf3cc71a5ce9cf3cf3cf3cd7d9]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 9857527190085693632
def wit : Circuit := ⟨[⟨.or,[4,2]⟩,⟨.and,[0,1]⟩,⟨.and,[3,4]⟩,⟨.or,[5,2]⟩,⟨.not,[9]⟩,⟨.or,[10,3]⟩,⟨.or,[11,1]⟩,⟨.and,[7,11]⟩,⟨.not,[8]⟩,⟨.and,[14,6]⟩,⟨.and,[13,9]⟩,⟨.and,[12,15]⟩,⟨.or,[16,17]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 20) (p2 := 22) (p3 := 30) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_132941__k13

theorem PEqualNP.Outside.V_meta_132941__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857527190085693632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857527190085693632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132941__k13.upper, PEqualNP.Outside.V_meta_132941__k13.lower⟩
