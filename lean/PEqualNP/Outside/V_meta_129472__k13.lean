import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129472__k13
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
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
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
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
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
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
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
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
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
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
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
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):LN->Option LN
 | c0::c1::c2::c3::rest=>
  if Nat.blt c0 c.2.2.1&&ab0 c pq a b z u v c0 then some (c0::c1::c2::c3::rest)
  else if Nat.blt c1 c.2.2.1&&ab0 c pq a b z u v c1 then some (c1::c0::c2::c3::rest)
  else if Nat.blt c2 c.2.2.1&&ab0 c pq a b z u v c2 then some (c2::c0::c1::c3::rest)
  else if Nat.blt c3 c.2.2.1&&ab0 c pq a b z u v c3 then some (c3::c0::c1::c2::rest)
  else match rest with | h::tl=>if ab0 c pq a b z u v h then some (if Nat.blt h c.2.2.1 then h::c0::c1::c2::tl else c0::c1::c2::c3::tl) else none | []=>none
 | _=>none
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else ab2s c (p++q) a b z u v hs
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | some (_::_::_::_::hs')=>some hs' | _=>none
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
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
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ab2s_ok {R T t k nx pq a b o u v hs hs'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v hs=some hs'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases hs with _ | ⟨c0,_ | ⟨c1,_ | ⟨c2,_ | ⟨c3,rest⟩⟩⟩⟩
 · cases h
 · cases h
 · cases h
 · cases h
 · unfold ab2s at h;dsimp only at h
   split at h
   · exact ad0 ht hn nk (ba.mp ‹_›).2
   · split at h
     · exact ad0 ht hn nk (ba.mp ‹_›).2
     · split at h
       · exact ad0 ht hn nk (ba.mp ‹_›).2
       · split at h
         · exact ad0 ht hn nk (ba.mp ‹_›).2
         · cases rest with | nil=>cases h | cons hi _=>dsimp only at h;split at h;exact ad0 ht hn nk ‹_›;cases h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 (0::1::2::3::hs) ho' fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+72,ws)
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
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
end Packed
open Packed
def g_bank:List (List Nat):=toC16 [0xffffaaaaffffaaaa,0xeeeeeeeeeeeeeeee,0xcc00cc00cc00cc00,0x5500550055005500,0x5555000055550000,0x2222222222222222,0xfcf0fcf0fcf0fcf0,0x5555555555005500,0xfffffffff0f0f0f0,0x4444444444444444,0xdd00dd00dd00dd00,0x3333333300000000,0x3300330033003300,0x33ff33ff00000000,0xfcfcfcfcfcfcfcfc,0xff00aa00ff00aa00,0x5555555500000000,0xffffffffff00ff00,0xcccc8888cccc8888,0xaaffaaff00000000,0xeeaaeeaaeeaaeeaa,0xffffffff55005500,0xfafafafafafafafa,0x30f030f030f030f0,0xfc00fc00fc00fc00,0xff00cc00ff00cc00,0xffffccccffffcccc,0xee00ee00ee00ee00,0xf0f0f0f00000000,0x555500005500,0xff000000ff00,0x88cc88cc88cc88cc,0x8888888888888888,0xffffffffcc00cc00,0xf0f00000f0f00000,0xaaeeaaeeaaeeaaee,0x1111111111001100,0xfff0fff0fff0fff0,0xaa00aa00aa00aa00,0xcccc0000cccc,0x3333222233332222,0xeeeeaaaaeeeeaaaa,0xcc00cc00cc00cc,0xcccccccc00000000,0xfcfc0000fcfc,0x3030303030303030,0xcc00cc00ff00ff00,0xff000000ff000000,0x22ee22ee22ee22ee,0xfcfcfcfcf0f0f0f0,0xffffaaaa00000000,0xffffaa00ffffaa00,0xff00ff00000000,0xffff2222ffff2222,0x5555555550505050,0xf0f00000f0f0000,0xffff8888ffff8888,0x5050505050505050,0xc0c0c0c0c0c0c0c,0xf000f000f000f0,0xf0f0f0f0,0xffaaffaaffaaffaa,0xfc00fc00fc00fc,0xeeeeeeeeaaaaaaaa,0xf0f00000f0f0,0xffffaaaaff00aa00,0xffff000000000000,0x3333333333003300,0xf0f0f0f0f0f0,0xf0f0a0a0f0f0a0a,0xaaaaaaaa00000000,0xfffffafaf0f0f0f0,0xff00ff00,0xddccddccddccddcc,0x550000005500,0xffffffffcccccccc,0xaaaa0000aaaa,0x5454545454545454,0xffff0000,0xffffffffdd00dd00,0xf000f000f000f000,0xf5f0f5f0f5f0f5f0,0xfcfc0000fcfc0000,0xf000f000f000f00,0x3333000033330000,0xfffff0f0fffff0f0,0xaeaeaeaeaeaeaeae,0xcccccccccc00cc00,0xffffffffaaaaaaaa,0xbbbbbbbbaaaaaaaa,0x5550555055505550,0xfafafafaf0f0f0f0,0xffffaaaa,0x22aa22aa22aa22aa,0xdddd8888dddd8888,0x4444444444004400,0xddddddddddccddcc,0xff33ff33ff00ff00,0xee00ee00ee00ee,0x5555444455554444,0xf0f0f0f000000000,0xffccffccffccffcc,0xfffff0f0f0f0f0f0,0xf0f0a0a0f0f0a0a0,0x4400440044004400,0x5555000055000000,0xff00ff0000000000,0xcccc0000cccc0000,0xeeeeeeee00000000,0xaaaaaaaaffffaaaa,0xfefefefef0f0f0f0,0xeeeeeeeee0e0e0e0,0xfcf00000fcf00000,0xaaaafafaaaaafafa,0xffaaaaaaffaaaaaa,0x1100110011001100,0xc0c0c0c0c0c0c0c0,0x5450545054505450,0xaaaafefeaaaafefe,0xddddccccddddcccc,0x3333333322222222,0x7700770077007700,0xffff00000000,0xa0a0a0a0a0a0a0a,0x7733773355005500,0xdd00cc00dd00cc00,0x3232323232323232,0xafafaaaaafafaaaa,0xfcfca8a8fcfca8a8,0xffffaaeeffffaaee,0xfffffffff000f000,0x3333333330303030,0xff00cc00ff00cc,0xaaaaeeeeaaaaeeee,0x5555550055555500,0xffffaaaaffff0000,0xffff000055000000,0xfffffafafffffafa,0xddddddddcccccccc,0xa0f0a0f0a0f0a0f0,0xbbaabbaabbaabbaa,0x5555555544444444,0xccccccccffffcccc,0xdcdcdcdcdcdcdcdc,0xffff0a0affff0a0a,0xffffff00ffffff00,0xffffaaaaffaaaaaa,0xeeeeeeeeee00ee00,0xdddddddddd00dd00,0x8888888888cc88cc,0xe0e0e0e0e0e0e0e,0xffffcc00ffffcc00,0xff000000ff0000,0xcccccccc,0xfcf0a8a0fcf0a8a0,0x444400004444,0xaaffaaffaaaaaaaa,0xfcf00000fcf0,0xfafaaaaafafaaaaa,0xeeeeeeeecccccccc,0x5050f0f0f0f0,0x33ff33ff30f030f0,0xfefefefefefefefe,0xff00aa00ff00aa,0xfff0aaa0fff0aaa0,0xccccccccfcfcfcfc,0xa8fca8fca8fca8fc,0x22ff22ff00000000,0xcececececececece,0xdc00dc00dc00dc00,0xfefeaaaafefeaaaa,0xfff0fff00000000,0xffffeeeeffffeeee,0xffff0f0f00000000,0x3333333311001100,0xffffffffffff0000,0x1111000011110000,0xffff0000ff000000,0xffff5500ffff5500,0x3ff03ff00000000,0x77ff77ff55005500,0xfefaaaaafefaaaaa,0xccccccccc0c0c0c0,0x555000005550,0xff33aa22ff33aa22,0xf5f5f5f5f0f0f0f0,0xffffffffc0c0c0c0,0x545400005454,0xffff00ccffff00cc,0xeaeaeaeaeaeaeaea,0xcceecceecceeccee,0x8888cccc8888cccc,0xff11aa00ff11aa00,0xcc00dd00cc00dd00,0xdd55dd55cc00cc00,0x1111111100000000,0xaafaaafaaafaaafa,0xaaffaaffa0f0a0f0,0xeeee0000eeee0000,0xe0e0e0e0e0e0e0e0,0xffffffff0000f0f0,0xccccfcfcccccfcfc,0xbb00bb00bb00bb00,0xaaaaaaaaeeeeeeee,0x2222666622226666,0xbbffbbffaaaaaaaa,0xcccc8888ffffaaaa,0xcccccc00cccccc00,0x3f3f3f3f00000000,0x30303030f0f0f0f0,0xbabababababababa,0x5555555544004400,0xffffaaaaaaaaaaaa,0xfff00000fff00000,0xaa00aa00aa00aa,0xffeeffeeffeeffee,0xcc44cc00cc44cc,0xf4f0f4f0f4f0f4f0,0xaafeaafeaafeaafe,0xaa00ff00aa00ff00,0x505000005050,0xf0f0f0f0f000f00,0xff005500ff005500,0xfcccfcccfcccfccc,0xffccccccffcccccc,0xfcfcccccfcfccccc,0xff003300ff003300,0xaaaa0000aaaa0000,0xdd11dd11dd00dd00,0xdc50dc50dc50dc50,0xf5f00000f5f00000,0xcc00cc00dd00dd00,0xbafabafabafabafa,0xffffaaaaf0f0a0a0,0xff00ee00ff00ee00,0xfa00fa00fa00fa00,0xcc44cc44cc44cc44,0xf3f0f3f0f3f0f3f0,0xa8a8a8a8a8a8a8a8,0x33ee33ee33ee33ee,0xcc008800cc008800,0xdd110000dd110000,0xfefefefe00000000,0x1111111110101010,0xffffffff11001100,0xcccceeeecccceeee,0x1010101010101010,0xffffffffeeeeeeee,0xeeeeeeee,0xf0f0f000f0f0f00,0xf0f0fff0f0f0fff0,0xf0f0fffff0f0f0f0,0xfff0fff0f0f0f0f0,0xf0f0f0f0fff0fff0,0xf0fff0fff0f0f0f0,0xdddd0000dddd0000,0xffffa0a0ffffa0a0,0x5f5f00005f5f0000,0x55ff000055ff0000,0xf0f0c0c0f0f0c0c,0x5400540054005400,0x5555555555550000,0xeeee0000eeee,0xa0a0a0a0a0a0a0a0,0x32fe32fe30f030f0,0xff008800ff008800,0xffffffffe0e0e0e0,0x1f1f1f1f00000000,0xfefefefe,0x10101010f0f0f0f0,0x33ff22aa33ff22aa,0xeeeeaaeeeeeeaaee,0xfffaaaaafffaaaaa,0xffff0000dd000000,0xffff22aaffff22aa,0xaaaaffaaaaaaffaa,0xaaaaaaaaffaaffaa,0x3333330033333300,0xfcfcf8f8fcfcf8f8,0xccccdcdcccccdcdc,0xccffccffcccccccc,0xfff00000fff0,0xffff0000ff00,0xfdf0fdf0fdf0fdf0,0xf500f500f500f500,0xcfcfcccccfcfcccc,0xffffcccccccccccc,0xaaaaaaaafafafafa,0xfc00cc00fc00cc00,0xeeeeeeeeeeaaeeaa,0xc8c8c8c8c8c8c8c8,0xf4f4f4f4f4f4f4f4,0xf3f3f3f3f0f0f0f0,0x33ff32fa30f030f0,0x3300770033007700,0x5511000055110000,0x5f0f55005f0f5500,0xccffccffc0f0c0f0,0xffffeeee00000000,0xffffaaaacccc8888,0xccccccccffffeeee,0x1111444411114444,0x6666666666666666,0x3322332233223322,0x7530753075307530,0xfe00fe00fe00fe00,0xccc0ccc0ccc0ccc0,0xeee0eee0eee0eee0,0xf0fcf0fcf0fcf0fc,0x3330333033303330,0xccfcccfcccfcccfc,0xfff0faf0fff0faf0,0xfffffffffc00fc00,0x5544554455445544,0xaaffaaaaaaffaaaa,0xdddddddddcdcdcdc,0xf5f50000f5f50000,0xffff88ccffff88cc,0xcccc4444cccc4444,0xcccccccc88888888,0xbbbbaaaabbbbaaaa,0x500050005000500,0xaa00aa00ff00ff00,0xffff3300ffff3300,0xaaaaaaaa,0xdddd8888ddcc88cc,0xeeeeeeee44004400,0xdd55dd55dd00dd00,0xffff550055005500,0xeeeeeeeeffffeeee,0xeeeeeeee0000eeee,0xcccc8888ccff88aa,0xdddcdddcdddcdddc,0xddddddddd0d0d0d0,0xeeffeeff44004400,0xff333333ff000000,0xfdf0fcf0fdf0fcf0,0xffff5555ffff5500,0x7777777777007700,0xcc88cc88cc88cc88,0xee22ee22ee22ee22,0xaaffaaff88cc88cc,0x55005500ffff5500,0xccffccccccffcccc,0xeeffeeff00000000,0xcccc8c8ccccc8c8c,0xcc00cc00cccccccc,0xff00aa00ffffaaaa,0xff22ff22ff22ff22,0xccc0ccc0ccc0ccc,0xcccccc00cccccc,0xcccc0c0ccccc0c0c,0xcccccccc0c0c0c0c,0xcccccccc0000cccc,0xecececececececec,0x32fa32fa32fa32fa,0x44cc44cc44cc44cc,0xeeeecccceeeecccc,0xcc00cc00ff00cc00,0x3c3c3c3c3c3c3c3c,0x33cc33cc33cc33cc,0x5454545450505050,0xcc00cc00fc00fc00,0xfcfcfcfcfcf0fcf0,0xa8a8fcfca8a8fcfc,0xaa22aa22aa22aa22,0xffff4444ffff4444,0x88888888cccccccc,0xfaaafaaafaaafaaa,0xcccccccceeeeeeee,0xff330000ff330000,0xfefe0000fefe0000,0xff0faa0aff0faa0a,0xf0f0a0a0ffffaaaa,0xee44ee00ee44ee,0xffbbaaaaffbbaaaa,0xf0f0f0f0d000d00,0x5450000054500000,0xbbbbbbbbbbaabbaa,0xdddd0000ddcc,0xbbbbbbbb00000000,0xffff8888ffff88cc,0xf0a0f0a0f0a0f0a,0xf5f00000f5f0,0xff55ff00ff55ff00,0xf5f05500f5f05500,0xeeeeee00eeeeee00,0xafaaafaaafaaafaa,0xeeeeeeaaeeeeeeaa,0xffffffff00005500,0xeeeeeeeeeeeeaaaa,0x1111110011111100,0xff00af00ff00af00,0x5550000055500000,0x20f020f020f020f0,0x555500000000,0xddd0ddd0ddd0ddd0,0xfafa0000fafa,0xfefafefafefafefa,0xdcdc0000dcdc,0xffff00aaffff00aa,0xeeffeeffcccccccc,0xfcfcfcfccccccccc,0xcc00cc00ffffcc00,0xeeeeeeeeeaeaeaea,0xf000ff00f000ff00,0x3333cccc3333cccc,0x8c8c8c8c8c8c8c8c,0xcf00cf00cf00cf00,0xcc00ff00cc00ff00,0xff00ff00cc00cc00,0xff000f00ff000f00,0xff00ff00f000f000,0xff000000ff00ff00,0xf0f0fcfcf0f0fcfc,0x3333333333330000,0x300030003000300,0xf300f300f300f300,0xdd11cc00dd11cc00,0x22ee66ee22ee66ee,0xff11ff11ff00ff00,0xcc00fcf0fcf0fcf0,0xcc44cc00cc44cc00,0x55dd00cc55dd00cc,0xffff22eeffff22ee,0x32fe32fe32fe32fe,0xccf0ccf0ccf0ccf0,0xccff88aaccff88aa,0x3333777700000000,0xfefefafaf0f0f0f0,0xffff5555ff005500,0xfdf00000fdf00000,0xdd000000dd00,0x4444444400004444,0x2222f2f22222f2f2,0xf0f0f5f5f0f0f0f0,0xdd00dd00dc00dc00,0xff33bb33ff00aa00,0x5555050500000000,0xffffaaee00000000,0xccccddddccccddcc,0x7777000077770000,0x7770777077707770,0xcccc88cccccc88cc,0xff00ee00ff00ee,0xffffeeee,0xeeeefefeeeeefefe,0xcc00cccccc00cccc,0xfef0fef0fef0fef0,0xcc0ccc0ccc0ccc0c,0xffffafaf00000000,0xffffaaaa0f0f0a0a,0xf0f0f5f0f0f0f5f0,0xffffaaff00000000,0xf0f0f0f0fffffafa,0xff00aa00ff00ff00,0x888c888c888c888c,0xdcccdcccdcccdccc,0xff00bb00ff00bb00,0x888888888c8c8c8c,0x5f5f5f5f00000000,0xc4c4c4c4c4c4c4c4,0x5555dddd0000cccc,0xee00ee00cc00cc00,0x5500440055004400,0xaa00aa00af00af00,0x2222222233332222,0xdd00cc00dd00cc,0xfafefafefafefafe,0xa0e0a0e0a0e0a0e,0xeeeaeeeaeeeaeeea,0xeeeeeeeeaaeeaaee,0x55550000ffff0000,0xffffa8a8ffffa8a8,0xcf0fcc00cf0fcc00,0x4400440055005500,0x2222aaaa2222aaaa,0xaaaaaaaaaa00aa00,0x1110111011101110,0xf0f0f0f0f0f0000,0xaf00af00af00af00,0xffffffaaffffffaa,0xffffffffffffaaaa,0x3300ff003300ff00,0x33003300ff00ff00,0xf000f00ff00ff00,0xf000f000ff00ff00,0xff00ff00ff00,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xfafafafaaaaaaaaa,0xcccccccccccc0000,0xccccccccffccffcc,0xcc000000cc00,0x330000003300,0xffff3333ffff0000,0xffff0000ffffaaaa,0xff550000ff550000,0xaaa0aaa0aaa0aaa0,0x77ff000055000000,0x33ff33ff20e020e0,0xff33ff77ff00ff00,0xcc00dd55cc00dd00,0xdcdc8888dcdc8888,0xa8f0a8f0a8f0a8f0,0xdc10dc10dc10dc10,0x33ff33ff22ee22ee,0xdd11dd11cc00cc00,0xfe00fe00fe00fe,0x3330777033307770,0x3333777730307070,0x3333777733007700,0xccff88ffcccc8888,0xcccf888acccf888a,0xcccc8888cfcf8a8a,0xccff88aacccc8888,0xdddd8888dd008800,0xdddd88ccdddd88cc,0xbbffbbff11001100,0xffffaaaa55000000,0xfc54fc00fc54fc,0xff55ff00005500,0xcc00ee00cc00ee00,0x9999999999cc99cc,0xcccc8888cccc88cc,0x3333220033332200,0xccccc8c8ccccc8c8,0xcccccc88cccccc88,0xcccccccccccc8888,0xeeee00eeeeee00ee,0xcfcf8a8acfcf8a8a,0x3300220033002200,0xf0f0f4f4f0f0f4f4,0xeeeeaaaa00000000,0x1111555500000000,0xee00ee00ff00ff00,0x3333323233333232,0xeeeeaeaeeeeeaeae,0xff00ff50ff00ff50,0xffffffff00005050,0xf0f0a0affffaaaa,0xf0f0f0a0f0f0f0a,0xccccddccccccddcc,0xf0f0f0f0f0f0a0a,0xff00ff55ff00ff00,0xaaa0fff0aaa0fff0,0xaaaaffffaa00ff00,0x5555440055554400,0xaaaafffaaaaafffa,0x5050555050505550,0xaaaaffffaaaaffaa,0x88888888cccc8888,0xddccccccddcccccc,0xffcceeccffcceecc,0x3130313031303130,0xfafffafff0f0f0f0,0xffff00005500,0x55005500f5f0f5f0,0xdd00dd00cc00cc00,0xfc30fc30fc30fc30,0xae00ae00ae00ae,0x5151515150505050,0xaa00aa00ff00aa00,0x33332222ffffaaaa,0xdd55cc00dd55cc00,0xddddcccc55550000,0xeaeaeeeeeaeaeeee,0xaaeeeeeeaaeeeeee,0xeeeeeeeeaaaaeeee,0xf555f555f000f000,0x545000005450,0xcc00cc00fcf0fcf0,0x33333333cccccccc,0xeaeeeaeeeaeeeaee,0x4444444440404040,0x5500550050005000,0xfc00fc00f000f000,0x33ff33ff22aa22aa,0x5700570057005700,0xdd550000dd550000,0xcc000000ffff0000,0xf3fff3fff0f0f0f0,0xfcf0cc00fcf0cc00,0xffffccccff00cc00,0x1100110055005500,0xffaaeeaaffaaeeaa,0xff33ff00000000,0xfffffcfcf0f0f0f0,0xffaabbaaffaabbaa,0x4440444044404440,0x7744774477447744,0x3f003f003f003f00,0x88aa88aa88aa88aa,0xf00ff000f00ff00,0xff00ff000f000f00,0xff00ff000000ff00,0xf2f2f2f2f2f2f2f2,0x404040404040404,0xffffffff55550000,0xffffffffa0a0a0a0,0xcd00cd00cd00cd00,0x5000500050005000,0x5500000055000000,0xaaff0000aaff0000,0xff00ff00aa00aa00,0x1100550011005500,0xc0c0ccccc0c0cccc,0xff00ff00ff000000,0xaaaaffffaaaaaaaa,0xc000c000c000c00,0xf0f0f0f0fcfcfcfc,0xcccccccc00cc00cc,0xffffccccffff0000,0x50505050f0f0f0f0,0xffff000055550000,0xffff0c0cffff0c0c,0x33ff000033ff0000,0xffffffff33003300,0xccffccff00000000,0xee00aa00ee00aa00,0xaaaa8888aaaa8888,0xffffcccc00000000,0xffcc0000ffcc0000,0x66ee66ee44004400,0xcc00dc50fcf0fcf0,0xfff08880fff08880,0xffff8888ff008800,0x7070f0f0f0f0,0xcdcd8888cdcd8888,0xdcdcd8d8dcdcd8d8,0xeeeeeeeecc00cc00,0xffee5500ffee5500,0xcccc8888dddd8888,0xdddd8888cccc8888,0xddddddddcccc8888,0xdd118800dd118800,0xffeeaaaaffeeaaaa,0x1f1f0a0a1f1f0a0a,0x11110000ffffaaaa,0xccfc88f8ccfc88f8,0x222e222e222e222e,0xccc08880ccc08880,0x3330222033302220,0xccfc88a8ccfc88a8,0x222222222e2e2e2e,0x2222222222ee22ee,0xcccc8888cc008800,0x3333222233002200,0xccccc8c8c0c0c0c0,0xbbeebbeebbeebbee,0x4450445044504450,0xccc88888ccc88888,0xcccc8888cc888888,0xfffff0f0fdf0f0f0,0xf0f020f0f0f0,0xddddd8d8ddddd8d8,0x2222727222227272,0x2222772222227722,0xddddd8d8d0d0d0d0,0x22fe22fe22fe22fe,0xf4f00000f4f00000,0x7733000055000000,0x773300005500,0x88cc88cca8fca8fc,0x88cc88ccaaff88cc,0x1155115510501050,0xdd55dd55dc50dc50,0xff337733ff005500,0xffbbbbbbffaaaaaa,0x1155115511001100,0x3333111133331100,0xfafa0000f0f0,0xffffaaaf00000000,0xb0b0b0b0b0f0b0f0,0xdddd0000ddcc0000,0xff008800ffff8888,0xeeee8888eeee8888,0xf0f08080f0f0808,0xffff8888,0xcccc8888ffff8888,0xf0f08080f0f08080,0xffff888800000000,0x7474747474747474,0xb8b8b8b8b8b8b8b8,0x8888f8f88888f8f8,0x7777777770707070,0x88ff88ff88888888,0x44ee44ee44ee44ee,0xeeeeaa00eeeeaa00,0xcccc8800cccc8800,0xf0f0a000f0f0a00,0xffffaa00,0xaf0faa00af0faa00,0xaa00aa00ffffaa00,0xeeee4400eeee4400,0xeeeeee00eeeeee,0xeeeeeeeeeeee0000,0xeeeeeeee00004444,0x2222eeee2222eeee,0xeeee2222eeee2222,0xf0faaaa0f0faaaa,0xaaaaffffaaaa,0x1111111111110000,0x2e2e2e2e2e2e2e2e,0xe2e2e2e2e2e2e2e2,0x3030707030307070,0xffffffffcccc8888,0x22222222eeeeeeee,0xeeeeeeee22222222,0xf0fef0fef0fef0fe,0xe0eee0eee0eee0ee,0x3333332233333322,0xccffcceeccffccee,0xcc00cc44cc00cc44,0xeeeeeeee00ee00ee,0x3333333333332222,0xccccddddcccccccc,0xcccc8888cccccccc,0xeeeeaaaaeeeeeeee,0xeeee4444eeee4444,0xfff05550fff05550,0xa8a0a8a0a8a0a8a0,0x5555004455550044,0xffff88aaffff88aa,0xffffee00ffffee00,0xee000000ee00,0x11ee11ee11ee11ee,0x8c8c88888c8c8888,0xee00ee00ff00ee00,0x22ff22ff20f020f0,0xdd00dd00ffffdd00,0xfdf00000fdf0,0xffff0000dd00,0xf2fff2fff0f0f0f0,0x22222222ffff2222,0xdddddd00dddddd00,0xdddddddddddd0000,0xcccccccc00004444,0x22ff22ff22222222,0xff44ff00004444,0xbbbbbbbbb0b0b0b0,0xbbbbbbbbbb00bb00,0x44444444ffff4444,0xcccc0808ffff0a0a,0xffffffffdc00dc00,0xdc00dc00dc00dc,0xdcdcdcdc50505050,0xcccc8800ffffaa00,0x54f054f054f054f0,0x54fc54fc50f050f0,0xb0f0b0f0b0f0b0f0,0xbbffbbff00000000,0xf1f0f1f0f1f0f1f0,0xf8fcf8fcf8fcf8fc,0xecfcecfcecfcecfc,0x7733000077330000,0x8ccc8ccc8ccc8ccc,0xa5f0a5f0a5f0a5f0,0x88cccccc88cccccc,0xf5f0f0f0f5f0f0f0,0xa0f0f0f0a0f0f0f0,0x55000000ffff0000,0x3333773300005500,0x33ff33ff11001100,0x4455445544444444,0xddccddcc55005500,0xaaff88ccaaff88cc,0xa8fca8fca0f0a0f0,0x2222222232323232,0xdddd5555cccc0000,0x5555f5f50000f0f0,0xff555555ff000000,0x33003300ffff3300,0xffccff0000cccc,0x1111000055550000,0xaeaeeeeeaeaeeeee,0x2222323222223232,0xf0f0aaaaf0f0aaaa,0xddddddccddddddcc,0x2222332222223322,0xeeaaeeeeeeaaeeee,0xffffaaaa0000aaaa,0xaaaaeeeeeeeeeeee,0xddddddddddddcccc,0x2222333322222222,0xd5d5d5d5c0c0c0c0,0x1515151500000000,0xaeaeaeae00000000,0xaeaaaeaaaeaaaeaa,0x1050105010501050,0xffffffffeeaaeeaa,0x1155115500000000,0xfefefefefafafafa,0x1010101050505050,0xaeeeaeeeaeeeaeee,0xeeaeeeaeeeaeeeae,0xfcfcececfcfcecec,0xaeaeaeaeeeeeeeee,0xeeeeeeeeaeaeaeae,0xeaeaeaeaeeeeeeee,0xffffffffff00aa00,0xffffeeeecccccccc,0xaaeeaaeeeeeeeeee,0x5550555050505050,0x2222222222aa22aa,0x3030303030f030f0,0x2222222222002200,0xeeaaeeaaeeeeeeee,0x5555505050505050,0x3333bbbb0000aaaa,0xffffffffdd00cc00,0x22ff33ff00000000,0xf0f0fcf0f0f0fcf0,0xa8a8fcfca0a0f0f0,0xfcfc0000f0f0,0xa8a0fcf0a8a0fcf0,0x3131313130303030,0x7755775533003300,0xaaaa8888ffffcccc,0xff55dd55ff00cc00,0x5454000054540000,0x54005400540054,0x5410541054105410,0xffff030300000000,0xfefa0000fefa0000,0xfffffffffcf0fcf0,0xfcf0fcf0,0xf0fcf000f0fcf0,0xfcf0fcf0fcf0,0xaaaafefaaaaafefa,0xffff030f00000000,0xaaaaeeaaaaaaeeaa,0xf3fff3fff000f000,0x5511440055114400,0xf333f333f000f000,0x33ff33ff30003000,0xbbbbbbbbbabababa,0x4444444454545454,0x4444444455554444,0xffeebbaaffeebbaa,0xffff0a0effff0a0e,0xffffaaee,0xeeffaaff00000000,0xee00aa00ff00ff00,0x5555444455004400,0xffffffffff00cc00,0xffcccc00ffcccc,0x5555555555004400,0xaaaa8888aaff88cc,0xaa00ee00aa00ee00,0x3232222232322222,0x5454444454544444,0xdc00dd00dc00dd00,0x3333222222222222,0x5555444444444444,0xf8f8f8f8f8f8f8f8,0xffaa0000ffaa,0xfefe0000fefe,0xffff00eeffff00ee,0xffff0f00ffff0f00,0xf0000000f00,0xffff0000f0f0,0xffeeeeeeffeeeeee,0xffff0000ffffff00,0xff002200ff002200,0xf4f40000f4f4,0xb0b0b0b0b0b0b0b0,0xec00ec00ec00ec00,0x4c4c4c4c4c4c4c4c,0x5f005f005f005f00,0x3700370037003700,0xff00fa00ff00fa00,0xff000500ff000500,0xce00ce00ce00ce00,0x3333020233330202,0xff000a00ff000a00,0x5500550000000000,0x55005500,0x1500150015001500,0x4500450045004500,0x5500550044004400,0x5500550000005500,0xee00cc00ee00cc00,0x4444cccc4444cccc,0x5500ff005500ff00,0xf3f3a2a2f3f3a2a2,0xffccaa88ffccaa88,0xffffaaaa33332222,0xc0ccccc0c0ccccc,0xcfcfcececfcfcece,0xf000f500f000f500,0xccccffccccccffcc,0xcccc00cccccc00cc,0xff55ff00000000,0xcccccccccccc,0xccccffffcccccccc,0xcccc0000cccccccc,0xf0f0f0f0a0a0a0a,0xa2a2a2a2a2a2a2a2,0xf0c0f0c0f0c0f0c,0xf0f0f0f0c0c0c0c,0xff00ff0033003300,0xcfcccfcccfcccfcc,0xc0ccc0ccc0ccc0cc,0xc0c0c0ccccccccc,0xafafafafaaaaaaaa,0xcfcfcfcfcccccccc,0xc0c0c0c0cccccccc,0xffaaffaaaaaaaaaa,0xffccffcccccccccc,0xcc00cccccccccc,0xf0f0fafaf0f0fafa,0x2200330022003300,0x7700330077003300,0xffff5555ffff0000,0x7755330077553300,0x7777333355550000,0x44444444cccccccc,0x3232323230303030,0xfa00fa00f000f000,0x55005500ff00ff00,0x3333222233330000,0xff00aa00ff000000,0xcc00cc00ee00ee00,0xcccccccc44444444,0xff00ff0055005500,0xfeaafeaafeaafeaa,0xffff0300ffff0300,0xff00fc00ff00fc00,0xff000300ff000300,0xae00ae00ae00ae00,0xffffcc00cc00cc00,0xaaee0000aaee,0x2200220022002200,0x3000300030003000,0xc0f0c0f0c0f0c0f0,0x3300000033000000,0xccff0000ccff0000,0x3300330000000000,0x33003300,0xfff0fcf0fff0fcf0,0xffffcccc,0xaa00aa00ee00ee00,0x2323222223232222,0xaf00aa00af00aa00,0xcf00cc00cf00cc00,0xcc00cc00cf00cf00,0xff00cc00cc00cc00,0xa0a0aaaaa0a0aaaa,0xfff0ff00fff0ff00,0xff00fff0ff00fff0,0x2a2a2a2a2a2a2a2a,0xdd119911dd009900,0xdd118800dd008800,0xa8a0fcf0a8f0fcf0,0xff118800ff118800,0x6666666666006600,0x2222767622227676,0x9999999999889988,0xdddd8888dd888888,0x8888dddd8888dd88,0x22ee22aa22ee22aa,0xccee88eeccee88ee,0x3232767632327676,0xdcdc9898dcdc9898,0x3333777722226666,0xdddd9999cccc8888,0xfef0aaa0fef0aaa0,0x3311220033112200,0xeeeeeaeae0e0e0e0,0x1111ee001111ee00,0x6666666666226622,0x6666666622226666,0xfdfdf8f8f0f0f0f0,0xdddd8888d0d08080,0x22fe22fe,0xdd110000dd00,0x7772222277722222,0x2222777222227772,0x7777222277222222,0x2222777722227722,0xdc508800dc508800,0xfc30a820fc30a820,0xff51aa00ff51aa00,0xdddd8888dcdc8888,0xdddd8888ddcc8888,0x7777222277332222,0xdddd8888ddff88aa,0xeeeeeaeaeaeaeaea,0x8888dddd8888ddcc,0xdddd8888dddd88cc,0xfcfca8ecfcfca8ec,0xaaeefefeaaeefefe,0xffff22aaffaa22aa,0xdd550000dd00,0x999c999c999c999c,0xdddc888cdddc888c,0x999999999c9c9c9c,0x8888dddd88ccddcc,0x6666666633336666,0xf7f00000f7f00000,0xffff000077000000,0x88ee88ee88ee88ee,0x88ff88ff80f080f0,0x77007700ffff7700,0xfcfc8888fcfc8888,0xfffff8f8f0f0f0f0,0x66006600660066,0x7770000077700000,0x777000007770,0xfff88888fff88888,0x7770777070707070,0x7777000077000000,0x777700007700,0xffff8888ff888888,0xe4e0e4e0e4e0e4e0,0xe0e0a0a0e0e0a0a,0xefefaaaaefefaaaa,0xfefefafafefefafa,0xffffaaaaeeeeaaaa,0xeeeeaaaaffffaaaa,0xeeeeeaeaeeeeeaea,0xe0e0e4e4e0e0e4e4,0xeeaaee00eeaaee,0xee44ee00ee44ee00,0x55ff00ee55ff00ee,0xe4e4e4e4e0e0e0e0,0xece0ece0ece0ece0,0x11cc11cc11cc11cc,0x3333eeee3333eeee,0xee22ee00ee22ee,0xecececece0e0e0e0,0x1e1e1e1e1e1e1e1e,0xfef00000fef0,0xff11ee00ff11ee00,0xfef00000fef00000,0x3333333322002200,0xeef0eef0eef0eef0,0x11ff11ff10f010f0,0xee00ee00ffffee00,0xeeffeeffe0f0e0f0,0x1111eeee1111eeee,0x11111111eeeeeeee,0xeeee0e00eeee0e00,0xfe00ee00fe00ee00,0xee00ee00fe00fe00,0xeee0eee0e0e0e0e0,0x20fc20fc20fc20fc,0xfd30fd30fd30fd30,0x22ff22ff00cc00cc,0xff33ff33dd00dd00,0xffffffffd000d000,0x2fff2fff00000000,0xffffffff0d000d00,0xf2fff2ff00000000,0xfdf0f0f0fdf0f0f0,0x20f0f0f020f0f0f0,0xffffffffdd000000,0x22ffffff00000000,0xf0f0d000f0f0d00,0xf0f0fdf0f0f0fdf0,0xffffffff0000dd00,0xffff22ff00000000,0xfdf0fdf0f0f0f0f0,0xf0f0f0f0d000d000,0xf0f0f0f0fdf0fdf0,0xd000d000f0f0f0f0,0xfdf0dd00fdf0dd00,0xdf0fdd00df0fdd00,0xfdf0fdf0dd00dd00,0xdd00dd00fdf0fdf0,0xdf0fdf0fdd00dd00,0xffffdd00dd00dd00,0xff332222ff332222,0xfff02220fff02220,0xffff2222ff002200,0xfffff2f2f0f0f0f0,0xd0d0f0f0f0f0,0xdddddddd55005500,0xd0d08080d0d0808,0xdddd888800000000,0xdddd8888,0xdddddd88dddddd88,0xdddddddddddd8888,0x2222777722222222,0xfe22fe22fe22fe22,0xfefe2222fefe2222,0x2222fefe2222fefe,0xdcd0dcd0dcd0dcd0,0xff22ee22ff22ee22,0x22ff22ee22ff22ee,0xdcdcdcdcd0d0d0d0,0xddd00000ddd00000,0xddd00000ddd0,0xfff22222fff22222,0xddd0ddd0d0d0d0d0,0xdddd0000dd000000,0xdddd0000dd00,0xffff2222ff222222,0xa0a0f4f4a0a0f4f4,0xbbffbbffb0f0b0f0,0x44004400ffff4400,0x44ff44ff40f040f0,0xbb00bb00ffffbb00,0x33ff33ff20a020a0,0xb3ffb3ffa0a0a0a0,0xc8ffc8ffc8c8c8c8,0x5510551055105510,0xff320000ff32,0xcdcdcd00cdcdcd00,0xffff00ceffff00ce,0xcecece00cecece00,0xff330a02ff330a02,0xff000a00ffff0a0a,0xcecece0acecece0a,0x23ff23ff00000000,0xd8dcd8dcd8dcd8dc,0xff50fa50ff50fa50,0xdc500000dc50,0xfcfca800fcfca800,0xfffffaf0f0f0f0f0,0x50f0f0f0f0f0,0xfefcaa00fefcaa00,0xaa00fefcaa00fefc,0xfcfe0000fcfe,0xfcf40000fcf4,0xaafcfe00aafcfe,0x99cc99cc99cc99cc,0xe4f0e4f0e4f0e4f0,0xdddddddd88cc88cc,0x7733222277332222,0x7430743074307430,0x7733773370307030,0x88cc88ccffff88cc,0xfafffaff50005000,0xa0a0f5f0a0a0f5f0,0xc4f0c4f0c4f0c4f0,0xaaff5500aaff5500,0xffffaaff55000000,0xcccc4400ffff5500,0xaaffaaff55005500,0xffaaaaaaffffaaaa,0xeaffeaffc0c0c0c0,0xeeffeeffcc00cc00,0xaafffaff0000f0f0,0xaaffaaff80c080c0,0x753000007530,0xa8fc88cca8fc88cc,0xaaffaaff0000a0f0,0x8acf88cc8acf88cc,0xa8fca8fc88cc88cc,0x7733773375307530,0xaaff88cc88cc88cc,0x5450fcf05450fcf0,0x5454fcfc5050f0f0,0xfcffa8aafcffa8aa,0xfc00a800fc00a800,0xfc00a800fc00a8,0xfc00fd00fc00fd00,0xaeaeaaaaaeaeaaaa,0xff30ba30ff30ba30,0xfcf0f8f0fcf0f8f0,0xcc00cc00ffffeeaa,0xf030a020f030a02,0x33003300ffffbbaa,0x3333666633336666,0x3333777700004444,0xcccc8888fcfcf8f8,0xff55ff00cc44cc,0xccccc8c8fffffafa,0xfc00ec00fc00ec00,0xff00fa00fffffafa,0xff55ff00f050f0,0xcccc8888fcfca8a8,0xff00aa00fff0faf0,0x5555555555000000,0xaaaaaaaaa0a0a0a0,0xff00fa00f000f000,0xcc00cc00ff00ee00,0xfca8fc00fca8fc,0xf8f0fcf0f8f0fcf0,0x5755030057550300,0xfef0fef0fcf0fcf0,0x32fa32fa30f030f0,0xdc50dc50fcf0fcf0,0xfcfca8a8fcfc0000,0xfefeaaaafcfc0000,0xaaaafefe0000fcfc,0x54505450fcf0fcf0,0xbafabafa30f030f0,0x31f531f530f030f0,0xc4f5c4f5c0f0c0f0,0xaaaa0808ffff0c0c,0xaaaa8800ffffcc00,0x5555dd550000cc00,0xeaffeaff00000000,0x5454540054545400,0xa8eca8eca8eca8ec,0xffffa800ffffa800,0x57ff57ff00000000,0xceeeceeeceeeceee,0xffff02aaffff02aa,0xabffabff00000000,0xffff03ff00000000,0x5555010055550100,0xfe00aa00fe00aa00,0xffff00aeffff00ae,0xaeaeae00aeaeae00,0xae00ae00aeaeaeae,0xeefaeefaeefaeefa,0xeeaaeeaaffffeeaa,0x5555555554505450,0xffff0000fcf00000,0xfcf00000ffff0000,0xfffffcf0fcf0fcf0,0xffffa8a0ffffa8a0,0x575f0000575f0000,0x575f575f00000000,0x33fff3ff0000f0f0,0xf3fcf3fcf3fcf3fc,0x5450440054504400,0x33ff33ff000030f0,0x23af22aa23af22aa,0x4505440045054400,0xbbffbbffbafabafa,0x4400440054505450,0x5555440044004400,0x22aa22aa33ff22aa,0x4400440055554400,0xf0f0a0e0f0f0a0e,0xaaee88ccaaee88cc,0x99aa99aa99aa99aa,0x4455445540504050,0xbbaabbaaffffbbaa,0xc3f0c3f0c3f0c3f0,0xccff3300ccff3300,0xccffccff33003300,0xccee88aaccee88aa,0xccfcccfcc0f0c0f0,0x8caf88aa8caf88aa,0xeeffeeffeafaeafa,0x7755775573507350,0x88aa88aaccff88aa,0xffffbbbbeeeeaaaa,0xcccc8888eeeeaaaa,0xbbbbeeeebbbbeeee,0x5550444055504440,0x5555444450504040,0xff33ff00cc00cc,0xaaaf888caaaf888c,0xaaaa8888afaf8c8c,0xff33ff00f030f0,0xcceeeeeecceeeeee,0xf5f0f4f0f5f0f4f0,0xffffffff55004400,0xaaffbbff00000000,0x5550545055505450,0xfff0fcf0f0f0f0f0,0xaaaaaaaaaa008800,0x3333333333000000,0x5555dddd5500ddcc,0x5555111155001100,0x55445500004444,0xeeeefefeaaaafafa,0xffeeeeeeffaaaaaa,0xffffa8a8ffffa0a0,0x575700005f5f0000,0xaaaafefeaaaafafa,0xfcfcfc00f0f0f0,0x23232222afafaaaa,0xffff8800ffffaa00,0x77ff000055ff0000,0x8c8c8888afafaaaa,0xdddc0000dddc,0xffff888cffff888c,0xffffffff00005550,0x3332222233322222,0xfffffffffc00cc00,0x3ff33ff00000000,0xdd00cd00dd00cd00,0xcd00cd00dd00dd00,0xdddd0000dcdc,0xff00aa00ff00af00,0xdc00dc00dd00dd00,0xf4f4f4f4f4f0f4f0,0x7777000077330000,0xcccc4444cccc4400,0xffff2222ffff22aa,0x5555444455554400,0xffff2222ffff2200,0xffff8888ffff88aa,0x3333222233222222,0xcc00dd00dd00dd00,0xdd00dd00dd00cc00,0xdd00cc00dd00dd00,0xf800f800f800f800,0xf7f0f7f0f7f0f7f0,0x80f080f080f080f0,0xffffffff77007700,0x88ff88ff00000000,0xff008800ff0088,0xbb88bb88bb88bb88,0x7777444477774444,0xbbbb8888bbbb8888,0x7777777744444444,0xbbbbbbbb88888888,0xf888f888f888f888,0x88f888f888f888f8,0xf8f88888f8f88888,0x8f8f88888f8f8888,0x88888888f8f8f8f8,0xff888888ff888888,0x7777770077777700,0x88ff888888ff8888,0xffff888888888888,0x7777777777770000,0x88888888ffff8888,0x1f001f001f001f00,0xe000e000e000e00,0xf100f100f100f100,0xef00ef00ef00ef00,0x10f010f010f010f0,0xffffffffee00ee00,0x11ff11ff00000000,0xff110000ff110000,0x1100ff001100ff00,0xff001100ff001100,0xee00ff00ee00ff00,0x11001100ff00ff00,0xff00ff00ee00ee00,0xfeeefeeefeeefeee,0xeee0eee0eee0eee,0xeefeeefeeefeeefe,0xee0eee0eee0eee0e,0xfefeeeeefefeeeee,0xe0eeeee0e0eeeee,0xeeee0e0eeeee0e0e,0xefefeeeeefefeeee,0xe0e0eeeee0e0eeee,0xeeeeeeeefefefefe,0xeeeeeeee0e0e0e0e,0xeeffeeeeeeffeeee,0xee00eeeeee00eeee,0xeeffeeffeeeeeeee,0xee00ee00eeeeeeee,0xffffeeeeeeeeeeee,0xeeeeeeeeeeee,0xf200f200f200f200,0xd000d000d000d000,0xd000d000d000d00,0xdd000000dd000000,0xffffdd00ffffdd00,0x22ff000022ff0000,0xdd00dd0000000000,0xdd00dd00,0xf0f02020f0f02020,0xf0f02020f0f0202,0xff002200ff0022,0xffff222200000000,0xffff2222,0x7722772277227722,0xf222f222f222f222,0x22f222f222f222f2,0xf2f22222f2f22222,0x2f2f22222f2f2222,0x22222222f2f2f2f2,0xff222222ff222222,0x22ff222222ff2222,0xffff222222222222,0xf4f40000f4f40000,0xf400f400f400f400,0xfb00fb00fb00fb00,0xff004400ff004400,0xf444f444f444f444,0xbbb0bbb0bbb0bbb0,0x44f444f444f444f4,0xf4f44444f4f44444,0x4444f4f44444f4f4,0x4f4f44444f4f4444,0x44444444f4f4f4f4,0xff444444ff444444,0xbbbbbb00bbbbbb00,0x44ff444444ff4444,0x44ff44ff44444444,0xffff444444444444,0xbbbbbbbbbbbb0000,0x1300130013001300,0xb300b300b300b300,0xeca0eca0eca0eca0,0xb3a0b3a0b3a0b3a0,0xececececa0a0a0a0,0xb3b3b3b3a0a0a0a0,0x3200320032003200,0xff32ff32ff32ff32,0xfac8fac8fac8fac8,0xfa32fa32fa32fa32,0xc8fac8fac8fac8fa,0xfafac8c8fafac8c8,0xfafa3232fafa3232,0x32323232fafafafa,0xc8c8c8c8fafafafa,0xfeccfeccfeccfecc,0xcdcccdcccdcccdcc,0xccccfefeccccfefe,0xfafafa00fafafa00,0xfa00fa00fafafafa,0xce00ce00ce00ce,0x3100310031003100,0x3b003b003b003b00,0xfdccfdccfdccfdcc,0xfffffffff500f500,0xaff0aff00000000,0xcccc0808cccc0808,0xff000a00ff000a,0xffff0a0a00000000,0xce0ace0ace0ace0a,0xf5c4f5c4f5c4f5c4,0xace0ace0ace0ace,0x3b0a3b0a3b0a3b0a,0xf5f5c4c4f5f5c4c4,0xa0acece0a0acece,0xcececece0a0a0a0a,0x3b3b3b3b0a0a0a0a,0xf5f5f500f5f5f500,0xaff0aff0a0a0a0a,0x2300230023002300,0x7300730073007300,0x7350735073507350,0x7373737350505050,0x3230323032303230,0xf0f0a000f0f0a000,0xffffaa0000000000,0xeac0eac0eac0eac0,0x54fc54fc54fc54fc,0xae0cae0cae0cae0c,0xba30ba30ba30ba30,0xeeccaa00eeccaa00,0x55ff44cc55ff44cc,0xaa00eeccaa00eecc,0xbb33aa00bb33aa00,0xeecceeccaa00aa00,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xbb33bb33aa00aa00,0xfaf0aa00faf0aa00,0xaa00faf0aa00faf0,0x55ff55ff50f050f0,0xaa00aa00faf0faf0,0xffffaa00aa00aa00,0x55ff55ff55ff0000,0xfca8fca8fca8fca8,0xf3a2f3a2f3a2f3a2,0x33aa33aa33aa33aa,0xffaacc88ffaacc88,0xffaa3322ffaa3322,0xfcfefcfefcfefcfe,0xc0e0c0e0c0e0c0e,0xffffcceeffffccee,0xccee0000ccee,0xfcf4fcf4fcf4fcf4,0xffffcc44ffffcc44,0xfc54fc54fc54fc54,0xcae0cae0cae0cae,0xff55cc44ff55cc44,0xaaccee00aaccee,0xffffffff44004400,0xfdfcfdfcfdfcfdfc,0xffffffff50005000,0xafffafff00000000,0xffffffff05000500,0xfafffaff00000000,0xffffffff55000000,0xaaffffff00000000,0xf0f05000f0f0500,0x3333110033331100,0xf5f0f5f0f0f0f0f0,0x50005000f0f0f0f0,0xd5c0d5c0d5c0d5c0,0x5d0c5d0c5d0c5d0c,0x5100510051005100,0x55cc55cc55cc55cc,0xddcc5500ddcc5500,0x5500ddcc5500ddcc,0x5500110055001100,0x7733550077335500,0x4400550044005500,0x55005500ddccddcc,0x5500550011001100,0x500550005005500,0x5500f5f05500f5f0,0x5500050055000500,0x5000550050005500,0xf5f0f5f055005500,0x5500550005000500,0x550055005500,0x5500550055000000,0xaaffaaffaaff0000,0x1100330011003300,0xbb003300bb003300,0xeeaacc00eeaacc00,0xbbaa3300bbaa3300,0xeeeeccccaaaa0000,0xbbbb3333aaaa0000,0x3333aaaa3333aaaa,0xccccaaaaccccaaaa,0xffaaaa00ffaaaa,0xff00aaaaff00aaaa,0x3f3f2a2a3f3f2a2a,0x303020203030202,0xc0c08080c0c0808,0xf0f0e0e0f0f0e0e,0xf3f3f2f2f3f3f2f2,0xfff0aaa0fff0aaa,0xf000a000f000a00,0xf0ffa0aaf0ffa0aa,0xc0c4c4c0c0c4c4c,0xf005f000f005f00,0xc0c0c4c4c0c0c4c4,0xf050f000f050f0,0xf0fff0faf0fff0fa,0xff00aaffffaaaa,0xffffaaaa00ff00aa,0x4444cccccccc,0x5500ff00ff00,0xff00ff00ff00aa00,0xff00ff0000005500,0x3300110033001100,0x3300bb003300bb00,0x3030323230303232,0xf000fa00f000fa00,0xffccddccffccddcc,0xfff0f5f0fff0f5f0,0xffaaff00000000,0xfcfc5454fcfc5454,0xc0caeae0c0caeae,0xcc00eeaacc00eeaa,0xffcc5544ffcc5544,0xccaaee00ccaaee,0x3300bbaa3300bbaa,0xcccceeee0000aaaa,0xffff5555cccc4444,0xaaaacccceeee,0xffff5555f0f05050,0xffaaff0000aaaa,0xaaaaccccaaaacccc,0x5555cccc5555cccc,0x8800cc008800cc00,0x3311330033113300,0xcccccccc44440000,0x3333333311110000,0x1100110033003300,0xbb00bb0033003300,0xc8c8c8c8c0c0c0c0,0xfafa0000f0f00000,0xcccc8888cccc0000,0xf0f0a0a0f0f00000,0xf0f0a0a0f0f0000,0xeaeaeaeac0c0c0c0,0x54545454fcfcfcfc,0xaeaeaeae0c0c0c0c,0xbabababa30303030,0xeeaaeeaacc00cc00,0xbbaabbaa33003300,0xeeeeaaaacccc0000,0x55554444ffffcccc,0xaaaaeeee0000cccc,0xbbbbaaaa33330000,0xfaaafaaaf000f000,0xfafaaaaaf0f00000,0xaaaafafa0000f0f0,0xafafaaaa0f0f0000,0xffaaaaaaff000000,0x3300330022002200,0xccffccff88aa88aa,0xffffccccaaaa8888,0xffff3333aaaa2222,0x3300330077007700,0xff33ff33ff22ff22,0x3300330011001100,0x33003300bb00bb00,0xcc00cc00eeaaeeaa,0x33003300bbaabbaa,0xffffcccc55554444,0xccccaaaaeeee,0x2200220033003300,0x7700770033003300,0xf500f500f000f000,0x3333111133330000,0xff005500ff000000,0xa8a8a8a8fcfcfcfc,0x5d5d5d5d0c0c0c0c,0x7575757530303030,0x7777555533330000,0xf5f55555f0f00000,0x5f5f55550f0f0000,0xea00ea00ea00ea00,0xf3c0f3c0f3c0f3c0,0xab00ab00ab00ab00,0xfc0cfc0cfc0cfc0c,0xa800a800a800a800,0x2aa02aa02aa02aa,0xfffffc00fffffc00,0xfc000000fc00,0xfc00fc0000000000,0xabaaabaaabaaabaa,0x5555545455555454,0xaaaa0202aaaa0202,0xff00fffcff00fffc,0xfcfcfc00fcfcfc00,0xfc00fc00fcfcfcfc,0xffffa2a2ffffa2a2,0xfbaafbaafbaafbaa,0x5555040455550404,0xff000c00ff000c00,0xaaaaaeaeaaaaaeae,0xff00f300ff00f300,0xf3f3f300f3f3f300,0xcff0cff0c0c0c0c,0xba00ba00ba00ba00,0xf2faf2faf2faf2fa,0x30f0000030f0000,0xfcf0fcf000000000,0x30f030f00000000,0xf0f0c000f0f0c00,0xc000c000f0f0f0f0,0xff33cc00ff33cc00,0xcc00fcf0cc00fcf0,0xfcf0fcf0cc00cc00,0xccffcc00ccffcc00,0x33ff33ff33003300,0x33ff33ff33ff0000,0xffcc3300ffcc3300,0xffff2200ffff2200,0xddff0000ddff0000,0x7755000077550000,0xffffffff30003000,0xcfffcfff00000000,0x5150515051505150,0xfcff0000fcff0000,0x5555110055551100,0xaaaabbaaaaaabbaa,0xfcfffcfff0f0f0f0,0xf3f03300f3f03300,0x300330003003300,0x3300f3f03300f3f0,0x3300030033000300,0x3f0f33003f0f3300,0x3000330030003300,0x3300330030003000,0x33003300f3f0f3f0,0x3300330003000300,0xffff330033003300,0x330033003300,0x3300330033000000,0xccffccffccff0000,0x3300330000003300,0xffff3333cccc0000,0xaa00bb00aa00bb00,0xffffcccc33330000,0xfff0ccc0fff0ccc0,0xafafaeaeafafaeae,0xf000f300f000f300,0xffffccccf0f0c0c0,0xaa008800aa008800,0xaa22aa00aa22aa,0xf000c000f000c00,0xff00cc0000000000,0xff00cc00,0xff00cc00ffffcccc,0x5050545450505454,0xf000fc00f000fc00,0x5555555500004444,0xfff03330fff03330,0xf0f0ccccf0f0cccc,0xffff3333f0f03030,0xffff3333ff003300,0xbb00aa00bb00aa00,0xee00ee00aa00aa00,0xffffeeeeffffaaaa,0xa8a8a8a8a0a0a0a0,0xfcfc0000f0f00000,0x5555444455550000,0xff00cc00ff000000,0xfcccfcccf000f000,0xfcfcccccf0f00000,0xccccfcfc0000f0f0,0xcfcfcccc0f0f0000,0xffccccccff000000,0xaa00aa00bb00bb00,0x555500004444,0xbb00bb00aa00aa00,0xffffbbbbffffaaaa,0x4444000055550000,0xf300f300f000f000,0x88008800aa00aa00,0xc000c000f000f000,0xc000c000f000f00,0xcc000000ff000000,0xcc000000ff00,0x5555111155550000,0xff003300ff000000,0xf3f33333f0f00000,0x3333f3f30000f0f0,0x3f3f33330f0f0000,0x3222322232223222,0x5444544454445444,0xffff5550ffff5550,0xbbbabbbabbbabbba,0x2232223222322232,0x4454445444544454,0x2322232223222322,0x4544454445444544,0x5555050055550500,0x3333030033330300,0xfa00aa00fa00aa00,0xfc00cc00fc00cc,0xf3003300f3003300,0xaa00fa00aa00fa00,0x4444545444445454,0xcc00fc00cc00fc00,0x3300f3003300f300,0x4545444445454444,0x3f0033003f003300,0x3232323222222222,0xfa00fa00aa00aa00,0x5454545444444444,0xfc00fc00cc00cc00,0xf300f30033003300,0xffff5555ffff5050,0x555500005050,0x330033003f003f00,0xaa00aa00fa00fa00,0xcc00cc00fc00fc,0x33003300f300f300,0x2323232322222222,0x4545454544444444,0x5555050555550000,0x3333030333330000,0x44444400444444,0x3322222233222222,0x55555500000000,0x5544444455444444,0x4444440044444400,0x505050005050500,0xbbbbbbaabbbbbbaa,0x4444554444445544,0x3030333030303330,0x2233222222332222,0x4455444444554444,0x3322332222222222,0x5544554444444444,0x3330333030303030,0x5555550055550000,0x3333330033330000,0xffffccccffffcc00,0x8888888888aa88aa,0xffff3333ffff3300,0x333300003300,0x2222222233223322,0x4444444455445544,0x2233223322222222,0xfafffafffafafafa,0xffffaaffffffaaaa,0xff00aa00aa00aa00,0xff00330033003300,0xaa00aa00aa00ff00,0x330033003300ff00,0xbbbbbbbbbbbbaaaa,0xcc00cc00cc00ff00,0xcc00cc00ff00cc,0x33003300ff003300,0x4444555544444444,0x5050555550505050,0x3030333330303030,0xff44ff44ff44ff44,0xbbbb0000bbbb0000,0xffffffff44444444,0xfa00fa00fa00fa,0xf0faf0faf0faf0fa,0xaaaaffff00000000,0xffff0000aaaa,0xf0f0f0f0fafafafa,0xfffffcfcfffffcfc,0xff0cff0cff0cff0c,0xc0c00000c0c,0xffcc0000ffcc,0xaaaa2222aaaa2222,0xff00ffccff00ffcc,0xffffffff0000cccc,0xffff333300000000,0xffff0000cccc,0xffff0000ffffcccc,0xffff0f0fffff0000,0xffffff00ffff0000,0xffff00ffffff0000]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x2e2e2e2e2e2e2e2e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4,8,32]
def s0_QM:List Nat:=[1,16,64,0x80]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 0x1111 0xffff s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (_:Nat):Nat×Nat:=(65536,65536)
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [7]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0xefe0efe0efe0efe
def s1_R:List Nat:=[0,1,2,3]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s1_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (_:Nat):Nat×Nat:=(65536,65536)
def s1s:=Packed.states g_in4 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [15]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x8a808a808a808a8
def s2_R:List Nat:=[0,1,2,3]
def s2_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[8,32,0x80,0x800]
def s2_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (_:Nat):Nat×Nat:=(65536,65536)
def s2s:=Packed.states g_in4 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [15]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0xaea0aea0aea0aea
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s3_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (_:Nat):Nat×Nat:=(65536,65536)
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [15]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 0 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0xacecacecacecacec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s4_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (_:Nat):Nat×Nat:=(65536,65536)
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 0 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0xac00ac00ac00ac
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,32,0x80]
def s5_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (_:Nat):Nat×Nat:=(65536,65536)
def s5s:=Packed.states g_in4 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [15]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 0 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0xacacacacacacacac
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,32,0x80]
def s6_QM:List Nat:=[1,2,16,64]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 0x1111 0xffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (_:Nat):Nat×Nat:=(65536,65536)
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 0 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T:Nat:=0xaceeec00aceeec
def s7_R:List Nat:=[0,1,2,3,4]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xa0a0a0a0a0a0a0a,3,[1,3,4],false):=mkSlice (w:=1) s7_B s0_B s0_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s7_B s4_B s4_L (by decide+kernel)
theorem s7_s_3:SliceProp true s7_R s7_T (0xff000000ff0000,3,[0,1,2],false):=mkSlice (w:=16) s7_B s6_B s6_L (by decide+kernel)
theorem s7_s_4:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false):=mkSlice (w:=0) s7_B s3_B s3_L (by decide+kernel)
theorem s7_s_5:SliceProp true s7_R s7_T (0x2222222222222222,3,[2,3,4],false):=mkSlice (w:=1) s7_B s0_B s0_L (by decide+kernel)
theorem s7_s_6:SliceProp true s7_R s7_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s7_B s2_B s2_L (by decide+kernel)
theorem s7_s_7:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s7_B s1_B s1_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xffff0000ffff0000,4,[0,1,2,3],false),(0xa0a0a0a0a0a0a0a,3,[1,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xff000000ff0000,3,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false),(0x2222222222222222,3,[2,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
 · exact s7_s_3
 · exact s7_s_4
 · exact s7_s_5
 · exact s7_s_6
 · exact s7_s_7
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,18,19,21,23],[0,1,4,8,12,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000]
def s7_QM:List Nat:=[1,2,16,0x100,0x1000,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 8 8 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (9,3)) else (65537,2)) else (65544,1))
def s7s:=Packed.states g_in5 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 2 [0x3567ca4a947c643]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 8 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
def s7_x_3:=toC16 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3:2=s7_d_3.length:=rfl
def s7_d_4:=s7s 9 [0x93745f286b4a67c62f,0xa947ca5a1ab179f28f,0xed23e943564b9416a5,0]
set_option maxHeartbeats 0 in
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nl:=2) (nx:=s7_x_3) (s7h 4 8 [0x1a1d]) s7_cfg s7_l_3 s7_n_3 rfl (by decide+kernel)
def s7_x_4:=toC16 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4:9=s7_d_4.length:=rfl
def s7_d_5:=s7s 9 [0x58fce0fc71c7e35a3f,0xc3b943b943f0a91f86,0xdc3fe]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=9) (nx:=s7_x_4) (s7h 6 8 [52]) s7_cfg s7_l_4 s7_n_4 rfl (by decide+kernel)
def s7_x_5:=toC16 s7_d_5
set_option maxHeartbeats 0 in
theorem s7_n_5:9=s7_d_5.length:=rfl
def s7_d_6:=s7s 1 [31]
set_option maxHeartbeats 0 in
theorem s7_l_6:LevelN true s7_T 6 s7_d_6:=levelStep_fast (nl:=9) (nx:=s7_x_5) (s7h 7 8 [0xde817]) s7_cfg s7_l_5 s7_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T:Nat:=0x6666666666666666
def s8_R:List Nat:=[0,1]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[2,4]
def s8_QM:List Nat:=[1,8]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0 3 2 2 4 5 15 s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (_:Nat):Nat×Nat:=(65536,65536)
def s8s:=Packed.states g_in2 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_2:=s8s 1 [3]
set_option maxHeartbeats 0 in
theorem s8_l_2:LevelN true s8_T 2 s8_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 0 [0]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T:Nat:=0x2c2c2c2c2c2c2c2c
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s9_B s8_B s8_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,32]
def s9_QM:List Nat:=[1,2,16,64,0x80]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 1 31 3 5 32 0x421 0x7fff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (_:Nat):Nat×Nat:=(65536,65536)
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:Nat:=0x388038803880388
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[8,0x80,0x100,0x200]
def s10_QM:List Nat:=[1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (_:Nat):Nat×Nat:=(65536,65536)
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_4:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 1 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T:Nat:=0x3e3e3e3e3e3e3e3e
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s11_B s8_B s8_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,4,8,16,32]
def s11_QM:List Nat:=[1,64,0x80]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 0x1249 0x7fff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (_:Nat):Nat×Nat:=(65536,65536)
def s11s:=Packed.states g_in3 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x3ce03ce03ce03ce
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s12_B s11_B s11_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[2,4,8,64,0x80,0x100,0x200]
def s12_QM:List Nat:=[1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (_:Nat):Nat×Nat:=(65536,65536)
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_4:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_4:LevelN true s12_T 4 s12_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 1 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T:Nat:=0x38a038a038a038a
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s13_B s0_B s0_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,0x80,0x100,0x200]
def s13_QM:List Nat:=[1,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (_:Nat):Nat×Nat:=(65544,65544)
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 2 [0x1c1b1ad1e]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 2 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
def s13_x_3:=toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3:2=s13_d_3.length:=rfl
def s13_d_4:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=2) (nx:=s13_x_3) (s13h 1 2 [0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T:Nat:=0xefa0efa0efa0efa
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s14_B s11_B s11_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s14_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (_:Nat):Nat×Nat:=(65536,65536)
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_4:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T:Nat:=0x1a1a1a1a1a1a1a1a
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s15_B s8_B s8_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,8,16]
def s15_QM:List Nat:=[1,4,32,64,0x80]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 31 3 5 32 0x421 0x7fff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (_:Nat):Nat×Nat:=(65536,65536)
def s15s:=Packed.states g_in3 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [7]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T:Nat:=0xfe0ea000fe0ea
def s16_R:List Nat:=[0,1,2,3,4]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s16_B s10_B s10_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xff00ff00ff00ff,5,[0,1,4,2],false):=mkSlice (w:=0) s16_B s14_B s14_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s16_B s12_B s12_L (by decide+kernel)
theorem s16_s_3:SliceProp true s16_R s16_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s16_B s13_B s13_L (by decide+kernel)
theorem s16_s_4:SliceProp true s16_R s16_T (0x2222222222222222,3,[4,3,2],true):=mkSlice (w:=1) s16_B s6_B s6_L (by decide+kernel)
theorem s16_s_5:SliceProp true s16_R s16_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s16_B s15_B s15_L (by decide+kernel)
theorem s16_s_6:SliceProp true s16_R s16_T (0x55005500550055,4,[1,4,2],false):=mkSlice (w:=0) s16_B s9_B s9_L (by decide+kernel)
theorem s16_s_7:SliceProp true s16_R s16_T (0xcc00cc00cc00cc,4,[0,2,4],false):=mkSlice (w:=2) s16_B s11_B s11_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x5555555555555555,5,[1,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,4,2],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x2222222222222222,3,[4,3,2],true),(0x4444444444444444,4,[2,3,4],false),(0x55005500550055,4,[1,4,2],false),(0xcc00cc00cc00cc,4,[0,2,4],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
 · exact s16_s_3
 · exact s16_s_4
 · exact s16_s_5
 · exact s16_s_6
 · exact s16_s_7
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(3,[(1,1,2)]),(7,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,13,14,15,16,17,18,19],[0,2,4,8,9,10,11,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,32,64,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000]
def s16_QM:List Nat:=[1,4,16,0x100,0x200,0x400,0x800,0x1000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 9 9 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (6,4)) else (4,3)) else (65544,2)) else (bif bt v 1 then (65541,2) else (65537,2)))
def s16s:=Packed.states g_in5 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [0x9410262]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 9 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
def s16_x_3:=toC16 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3:1=s16_d_3.length:=rfl
def s16_d_4:=s16s 7 [0x4093804427009456,0x58de504094c2ae514c,0x76d1bbb]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=1) (nx:=s16_x_3) (s16h 2 9 [60]) s16_cfg s16_l_3 s16_n_3 rfl (by decide+kernel)
def s16_x_4:=toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4:7=s16_d_4.length:=rfl
def s16_d_5:=s16s 6 [0xe1563f883f9437003e,0x370fc2047]
set_option maxHeartbeats 0 in
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nl:=7) (nx:=s16_x_4) (s16h 18 9 [0x2920a0e69c914eb873,3]) s16_cfg s16_l_4 s16_n_4 rfl (by decide+kernel)
def s16_x_5:=toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5:6=s16_d_5.length:=rfl
def s16_d_6:=s16s 1 [31]
set_option maxHeartbeats 0 in
theorem s16_l_6:LevelN true s16_T 6 s16_d_6:=levelStep_fast (nl:=6) (nx:=s16_x_5) (s16h 3 9 [21]) s16_cfg s16_l_5 s16_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T:Nat:=0x2ac82ac82ac82ac8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s17_B s8_B s8_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s17_B s9_B s9_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s17_B s0_B s0_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
 · exact s17_s_2
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000]
def s17_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 2 [0x74d4290e976f2a]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 3 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
def s17_x_3:=toC16 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3:2=s17_d_3.length:=rfl
def s17_d_4:=s17s 3 [0x2a0f841f0e91b]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=2) (nx:=s17_x_3) (s17h 2 3 [6]) s17_cfg s17_l_3 s17_n_3 rfl (by decide+kernel)
def s17_x_4:=toC16 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4:3=s17_d_4.length:=rfl
def s17_d_5:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nl:=3) (nx:=s17_x_4) (s17h 2 3 [2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T:Nat:=0xeeefaea0eeefaea
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s18_B s17_B s17_L (by decide+kernel)
def s18_Z:List SliceD:=[(0x5555555555555555,6,[1,2,3,4],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,2,4,8,10,16,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def s18_QM:List Nat:=[1,4,16,0x100,0x400,0x10000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (_:Nat):Nat×Nat:=(65536,65536)
def s18s:=Packed.states g_in5 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_6:=s18s 1 [31]
set_option maxHeartbeats 0 in
theorem s18_l_6:LevelN true s18_T 6 s18_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 1 [0]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T:Nat:=0x88b088b088b088b0
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s19_B s6_B s6_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s19_B s0_B s0_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[16,32,0x80,0x800,0x8000]
def s19_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (_:Nat):Nat×Nat:=(65544,65544)
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 2 [0x3b0dc01e]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 2 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
def s19_x_3:=toC16 s19_d_3
set_option maxHeartbeats 0 in
theorem s19_n_3:2=s19_d_3.length:=rfl
def s19_d_4:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=2) (nx:=s19_x_3) (s19h 1 2 [0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T:Nat:=0x1afa1afa1afa1afa
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s20_B s15_B s15_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000]
def s20_QM:List Nat:=[1,4,0x100,0x400,0x2000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (_:Nat):Nat×Nat:=(65536,65536)
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_4:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T:Nat:=0x3efe3efe3efe3efe
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s21_B s11_B s11_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s21_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (_:Nat):Nat×Nat:=(65536,65536)
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 1 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T:Nat:=0x6e6e6e6e6e6e6e6e
def s22_R:List Nat:=[0,1,2]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s22_B s8_B s8_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4,8,32,64]
def s22_QM:List Nat:=[1,16,0x80]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 7 5 3 8 0x1249 0x7fff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (_:Nat):Nat×Nat:=(65536,65536)
def s22s:=Packed.states g_in3 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [7]
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:Nat:=0x3ceffce03ceffce
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s23_B s22_B s22_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s23_B s11_B s11_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,5,[4,3,2,1],true):=mkSlice (w:=1) s23_B s19_B s19_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_4:SliceProp true s23_R s23_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s23_B s12_B s12_L (by decide+kernel)
theorem s23_s_5:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false):=mkSlice (w:=0) s23_B s21_B s21_L (by decide+kernel)
theorem s23_s_6:SliceProp true s23_R s23_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s23_B s15_B s15_L (by decide+kernel)
theorem s23_s_7:SliceProp true s23_R s23_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_8:SliceProp true s23_R s23_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s23_B s0_B s0_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x505050505050505,4,[1,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,5,[4,3,2,1],true),(0x5050505050505050,3,[1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
 · exact s23_s_4
 · exact s23_s_5
 · exact s23_s_6
 · exact s23_s_7
 · exact s23_s_8
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(0,0,1)]),(7,[]),(8,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,6,7,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25],[0,4,5,16,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[2,4,8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s23_QM:List Nat:=[1,16,32,0x10000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 10 10 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65539,3) else (65537,3)) else (65544,2)) else (65541,1))
def s23s:=Packed.states g_in5 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [0x65de3861]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 10 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
def s23_x_3:=toC16 s23_d_3
set_option maxHeartbeats 0 in
theorem s23_n_3:1=s23_d_3.length:=rfl
def s23_d_4:=s23s 7 [0xf1c259ca8590cb3859,0x2e517a6e8bc32ef11e,0x5e3047]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=1) (nx:=s23_x_3) (s23h 2 10 [59]) s23_cfg s23_l_3 s23_n_3 rfl (by decide+kernel)
def s23_x_4:=toC16 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4:7=s23_d_4.length:=rfl
def s23_d_5:=s23s 6 [0xf507e1963f083f383b,0x1785e607]
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=7) (nx:=s23_x_4) (s23h 13 10 [0x3229268691a0]) s23_cfg s23_l_4 s23_n_4 rfl (by decide+kernel)
def s23_x_5:=toC16 s23_d_5
set_option maxHeartbeats 0 in
theorem s23_n_5:6=s23_d_5.length:=rfl
def s23_d_6:=s23s 1 [31]
set_option maxHeartbeats 0 in
theorem s23_l_6:LevelN true s23_T 6 s23_d_6:=levelStep_fast (nl:=6) (nx:=s23_x_5) (s23h 3 10 [21]) s23_cfg s23_l_5 s23_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T:Nat:=0x2aea2aea2aea2aea
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s24_B s0_B s0_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x2000]
def s24_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (_:Nat):Nat×Nat:=(65536,65536)
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T:Nat:=0x3aa03aa03aa03aa
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s25_B s0_B s0_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x3333333333333333,3,[0,3,2],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,32,0x80,0x100,0x200]
def s25_QM:List Nat:=[1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (_:Nat):Nat×Nat:=(65536,65536)
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0x88a088a088a088a0
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
def s26_Z:List SliceD:=[]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=fun _ h=>by cases h
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide+kernel)
def s26_PM:List Nat:=[32,0x80,0x800,0x8000]
def s26_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (_:Nat):Nat×Nat:=(65536,65536)
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 0 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T:Nat:=0x38aaaaa038aaaaa
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,21,23),(2,17,21),(3,16,24),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s27_B s13_B s13_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xf000f000f000f00,3,[0,4,1],false):=mkSlice (w:=8) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0x3300330033003300,3,[0,4,2],false):=mkSlice (w:=8) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_3:SliceProp true s27_R s27_T (0xf0f00000f0f0000,3,[0,3,1],false):=mkSlice (w:=16) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_4:SliceProp true s27_R s27_T (0x3333333333333333,4,[0,3,4,2],false):=mkSlice (w:=0) s27_B s3_B s3_L (by decide+kernel)
theorem s27_s_5:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,4,[0,3,4,1],false):=mkSlice (w:=0) s27_B s24_B s24_L (by decide+kernel)
theorem s27_s_6:SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s27_B s25_B s25_L (by decide+kernel)
theorem s27_s_7:SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[4,3,2,1],true):=mkSlice (w:=1) s27_B s26_B s26_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf000f000f000f00,3,[0,4,1],false),(0x3300330033003300,3,[0,4,2],false),(0xf0f00000f0f0000,3,[0,3,1],false),(0x3333333333333333,4,[0,3,4,2],false),(0xf0f0f0f0f0f0f0f,4,[0,3,4,1],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,4,[4,3,2,1],true)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
 · exact s27_s_3
 · exact s27_s_4
 · exact s27_s_5
 · exact s27_s_6
 · exact s27_s_7
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,1,2)]),(4,[]),(5,[]),(6,[]),(7,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,9,11,13,15,17,19,23,24,25],[0,2,4,6,8,10,12,14,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,32,0x80,0x200,0x800,0x2000,0x8000,0x20000,0x80000,0x800000,0x1000000,0x2000000]
def s27_QM:List Nat:=[1,4,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x40000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 9 9 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65541,1))
def s27s:=Packed.states g_in5 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_4:=s27s 2 [0x1c14592837]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 9 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide+kernel)
def s27_x_4:=toC16 s27_d_4
set_option maxHeartbeats 0 in
theorem s27_n_4:2=s27_d_4.length:=rfl
def s27_d_5:=s27s 6 [0x6707f307e1ee3f143f,0x16876707]
set_option maxHeartbeats 0 in
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nl:=2) (nx:=s27_x_4) (s27h 3 9 [0x301]) s27_cfg s27_l_4 s27_n_4 rfl (by decide+kernel)
def s27_x_5:=toC16 s27_d_5
set_option maxHeartbeats 0 in
theorem s27_n_5:6=s27_d_5.length:=rfl
def s27_d_6:=s27s 1 [31]
set_option maxHeartbeats 0 in
theorem s27_l_6:LevelN true s27_T 6 s27_d_6:=levelStep_fast (nl:=6) (nx:=s27_x_5) (s27h 4 9 [0xe0]) s27_cfg s27_l_5 s27_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T:Nat:=0xa8aca8aca8aca8ac
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s28_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (_:Nat):Nat×Nat:=(65536,65536)
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 0 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0xa8acececa8acecec
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s29_B s4_B s4_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,18,19,21,23,27,29,31],[0,1,4,8,9,12,16,17,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s29_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 2 2 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 2 [0x6ac4e16a36]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 2 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
def s29_x_3:=toC16 s29_d_3
set_option maxHeartbeats 0 in
theorem s29_n_3:2=s29_d_3.length:=rfl
def s29_d_4:=s29s 5 [0xe1ae2fa837102ff437,0x1286]
set_option maxHeartbeats 0 in
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nl:=2) (nx:=s29_x_3) (s29h 1 2 [1]) s29_cfg s29_l_3 s29_n_3 rfl (by decide+kernel)
def s29_x_4:=toC16 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4:5=s29_d_4.length:=rfl
def s29_d_5:=s29s 1 [31]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=5) (nx:=s29_x_4) (s29h 3 2 [3]) s29_cfg s29_l_4 s29_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x8888b0a08888b0a0
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,4,5),(1,12,14),(2,1,5),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xff00ff00ff00ff00,5,[0,1,2,4],false):=mkSlice (w:=8) s30_B s19_B s19_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2,4],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[5,7,12,13,15,19,23,27,31],[0,1,2,3,4,6,8,9,10,11,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[32,0x80,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s30_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x800,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 0x7fffff 9 23 0x800000 (ofL [0x400000800001,0x80000100000200,0x20000040000,16]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffff]) s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (_:Nat):Nat×Nat:=(65536,65536)
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_5:=s30s 1 [31]
set_option maxHeartbeats 0 in
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 1 [0]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T:Nat:=0x88ba88ba88ba88ba
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
def s31_Z:List SliceD:=[]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=fun _ h=>by cases h
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide+kernel)
def s31_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s31_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (_:Nat):Nat×Nat:=(65536,65536)
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_3:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_3:LevelN true s31_T 3 s31_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 0 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T:Nat:=0xa8fcac00a8fcac
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s32_B s28_B s28_L (by decide+kernel)
theorem s32_s_1:SliceProp true s32_R s32_T (0x3333333333333333,4,[2,0,3,4],false):=mkSlice (w:=0) s32_B s2_B s2_L (by decide+kernel)
theorem s32_s_2:SliceProp true s32_R s32_T (0xcccccccccccccccc,4,[4,3,2,0],true):=mkSlice (w:=2) s32_B s31_B s31_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2,4],false),(0x3333333333333333,4,[2,0,3,4],false),(0xcccccccccccccccc,4,[4,3,2,0],true)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s32_s_0
 · exact s32_s_1
 · exact s32_s_2
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15,19,21,23],[0,1,4,6,8,9,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[4,8,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def s32_QM:List Nat:=[1,2,16,64,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 3 3 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (_:Nat):Nat×Nat:=(65536,65536)
def s32s:=Packed.states g_in5 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_5:=s32s 1 [31]
set_option maxHeartbeats 0 in
theorem s32_l_5:LevelN true s32_T 5 s32_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 3 [0]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T:Nat:=0xeee2eee2eee2eee2
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s33_B s6_B s6_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s33_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (_:Nat):Nat×Nat:=(65536,65536)
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_3:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_3:LevelN true s33_T 3 s33_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def stop_T:Nat:=0x22ee76fe20f074f0
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,2,10),(4,10,26),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xf0000000000,3,[0,1],false):=mkSlice (w:=40) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x404040404040404,3,[5,3,4],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x44444444,3,[2,3,4],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x55005500550055,4,[1,2,5,4],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xf0f00000f0f,6,[5,1,3,0],false):=mkSlice (w:=0) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0x55000000550000,3,[1,2,5],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x33000000330000,3,[0,2,5],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[3,1,4,0],true):=mkSlice (w:=36) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xff0000000000,4,[2,0,1],false):=mkSlice (w:=40) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x4444444444444444,4,[2,5,3,4],false):=mkSlice (w:=2) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xcccc,3,[2,3,0],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xff000000ff00,5,[2,5,1,0],false):=mkSlice (w:=8) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x3333000033330000,4,[0,2,5,3],false):=mkSlice (w:=16) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xff00ff00,5,[2,0,4,1],false):=mkSlice (w:=8) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0x3333333333333333,6,[0,2,5,3,4],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0x33003300330033,4,[0,2,5,4],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[0,2,5,1,3],false):=mkSlice (w:=16) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xf0000000f00,4,[5,1,0],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,5,3,4],false):=mkSlice (w:=0) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xf0f0000000000000,3,[0,1,3],false):=mkSlice (w:=52) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xc0c00000c0c,3,[5,3,0],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xff000000ff0000,4,[2,5,0,1],false):=mkSlice (w:=16) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xf000f0000000000,4,[0,4,1],false):=mkSlice (w:=40) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xf000f000f000f00,5,[5,0,4,1],false):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xcccc0000cccc,4,[2,5,3,0],false):=mkSlice (w:=2) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[3,1,5,0],true):=mkSlice (w:=20) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xf000f000,3,[1,4,0],true):=mkSlice (w:=12) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xffff00000000,5,[2,0,1,3],false):=mkSlice (w:=32) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[2,5,0,4,1],false):=mkSlice (w:=8) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf0f00000000,4,[0,1,3],false):=mkSlice (w:=32) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xffffffff,7,[2,0,4,1,3],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xffffffff00000000,7,[2,0,4,1,3],false):=mkSlice (w:=32) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xff00,3,[2,1,0],false):=mkSlice (w:=8) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xf0f000000000000,3,[0,1,3],false):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xf0f0f0f0,4,[3,1,4,0],true):=mkSlice (w:=4) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[5,0,1,3],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[3,1,4,5,0],true):=mkSlice (w:=4) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xf000f00000000000,3,[1,4,0],true):=mkSlice (w:=44) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xffff0000ffff,7,[2,5,1,3,0],false):=mkSlice (w:=0) stop_B s18_B s18_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xf0000000000,3,[0,1],false),(0x404040404040404,3,[5,3,4],false),(0x44444444,3,[2,3,4],false),(0x55005500550055,4,[1,2,5,4],false),(0xf0f00000f0f,6,[5,1,3,0],false),(0x55000000550000,3,[1,2,5],false),(0x33000000330000,3,[0,2,5],false),(0xf0f0f0f000000000,5,[3,1,4,0],true),(0xff0000000000,4,[2,0,1],false),(0x4444444444444444,4,[2,5,3,4],false),(0xcccc,3,[2,3,0],false),(0xff000000ff00,5,[2,5,1,0],false),(0x3333000033330000,4,[0,2,5,3],false),(0xff00ff00,5,[2,0,4,1],false),(0x3333333333333333,6,[0,2,5,3,4],false),(0x33003300330033,4,[0,2,5,4],false),(0xffff0000ffff0000,6,[0,2,5,1,3],false),(0xf0000000f00,4,[5,1,0],false),(0x5555555555555555,7,[1,2,5,3,4],false),(0xf0f0000000000000,3,[0,1,3],false),(0xc0c00000c0c,3,[5,3,0],false),(0xff000000ff0000,4,[2,5,0,1],false),(0xf000f0000000000,4,[0,4,1],false),(0xf000f000f000f00,5,[5,0,4,1],false),(0xcccc0000cccc,4,[2,5,3,0],false),(0xf0f00000f0f00000,4,[3,1,5,0],true),(0xf000f000,3,[1,4,0],true),(0xffff00000000,5,[2,0,1,3],false),(0xff00ff00ff00ff00,7,[2,5,0,4,1],false),(0xf0f00000000,4,[0,1,3],false),(0xffffffff,7,[2,0,4,1,3],false),(0xffffffff00000000,7,[2,0,4,1,3],false),(0xff00,3,[2,1,0],false),(0xf0f000000000000,3,[0,1,3],false),(0xf0f0f0f0,4,[3,1,4,0],true),(0xf0f00000f0f0000,4,[5,0,1,3],false),(0xf0f0f0f0f0f0f0f0,6,[3,1,4,5,0],true),(0xf000f00000000000,3,[1,4,0],true),(0xffff0000ffff,7,[2,5,1,3,0],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_38
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(4,[(0,1,2)]),(28,[(1,2,3)]),(29,[]),(30,[]),(31,[]),(30,[(1,1,2)]),(28,[(1,2,4)]),(31,[(1,1,2)]),(13,[(1,1,2)]),(32,[]),(4,[(0,1,3)]),(4,[(2,1,3)]),(33,[]),(34,[]),(18,[(1,2,3)]),(31,[(0,3,4)]),(28,[(2,2,4)]),(28,[(3,2,4)]),(18,[(1,1,2)]),(30,[(3,1,2)]),(31,[(1,1,3)]),(35,[]),(28,[(1,2,4),(1,2,3)]),(18,[(0,0,4)]),(18,[(2,0,3)]),(14,[(3,0,4)]),(31,[(3,1,3)]),(18,[(1,1,3)]),(18,[(3,1,4)]),(18,[(2,2,3)]),(7,[(0,0,1)]),(28,[(0,2,4)]),(18,[(3,2,4)]),(31,[(2,1,3)]),(28,[(1,0,4)]),(31,[(1,1,3),(1,1,2)]),(31,[(2,1,3),(3,5,4)]),(28,[(1,2,3),(2,2,4)]),(31,[(0,1,3)]),(36,[(2,2,4)]),(14,[(1,2,3)]),(31,[(2,1,3),(1,1,2)]),(14,[(1,2,3),(2,5,0)]),(7,[(2,2,3)]),(14,[(0,1,4)]),(18,[(1,2,3),(0,5,0)]),(30,[(2,0,2)]),(31,[(0,3,4),(1,1,2)]),(13,[(2,0,3)]),(14,[(2,1,3)]),(14,[(1,0,3)]),(30,[(2,0,1)]),(31,[(1,1,3),(1,1,2),(0,3,4)]),(18,[(1,2,3),(0,5,4)]),(31,[(0,3,4),(1,1,3)]),(4,[(0,1,2),(3,4,0)]),(30,[(0,0,3)]),(28,[(2,2,4),(1,5,3)]),(28,[(0,2,4),(1,5,3)]),(18,[(1,1,3),(0,5,4)]),(31,[(1,1,3),(0,5,4)]),(31,[(0,3,4),(3,1,3)]),(14,[(1,2,3),(0,5,4)]),(4,[(2,1,3),(0,1,2)]),(18,[(3,2,4),(3,5,0)]),(28,[(1,0,4),(1,2,3)]),(18,[(2,0,3),(3,5,4)]),(28,[(2,2,4),(1,0,4)]),(37,[]),(18,[(1,2,3),(2,0,3)]),(30,[(2,0,1),(1,1,2)]),(38,[(2,2,4),(0,2,3)]),(18,[(1,2,3),(2,5,0)]),(28,[(2,2,4),(1,2,3),(1,4,0)]),(28,[(0,2,4),(1,0,4)]),(30,[(2,0,1),(3,5,3)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,10,12,13,14,20,21,22,23,29,33,34,35,36,37,38,39,41,42,44,45,46,49,50,51,53,54,55,57,61],[0,1,2,3,8,9,11,15,16,17,18,19,24,25,26,27,28,30,31,32,40,43,47,48,52,56,58,59,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[16,32,64,0x80,0x400,0x1000,0x2000,0x4000,0x100000,0x200000,0x400000,0x800000,0x20000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x2000000000000000]
def stop_QM:List Nat:=[1,2,4,8,0x100,0x200,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000,0x100000000,0x10000000000,0x80000000000,0x800000000000,0x1000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 105 105 0x7fffffff 33 31 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (521,12)) else (bif bt v 11 then (426,12) else (399,12))) else (bif bt v 10 then (bif bt v 11 then (397,12) else (253,12)) else (bif bt v 11 then (250,12) else (242,12)))) else (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (241,12) else (233,12)) else (bif bt v 11 then (85,12) else (78,12))) else (bif bt v 10 then (628,11) else (564,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (271,11) else (252,11)) else (bif bt v 10 then (247,11) else (208,11))) else (bif bt v 9 then (bif bt v 10 then (90,11) else (89,11)) else (bif bt v 10 then (88,11) else (87,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (86,11) else (83,11)) else (bif bt v 10 then (82,11) else (81,11))) else (bif bt v 9 then (bif bt v 10 then (80,11) else (79,11)) else (bif bt v 10 then (77,11) else (76,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (75,11) else (74,11)) else (bif bt v 10 then (73,11) else (72,11))) else (bif bt v 9 then (65539,10) else (290,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (71,10) else (70,10)) else (bif bt v 9 then (69,10) else (68,10))) else (bif bt v 8 then (bif bt v 9 then (67,10) else (63,10)) else (bif bt v 9 then (62,10) else (61,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (58,10) else (56,10)) else (bif bt v 9 then (31,10) else (17,10))) else (bif bt v 8 then (66,9) else (65,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (64,9) else (60,9)) else (bif bt v 8 then (59,9) else (57,9))) else (bif bt v 7 then (bif bt v 8 then (55,9) else (54,9)) else (bif bt v 8 then (53,9) else (52,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (50,9) else (49,9)) else (bif bt v 8 then (48,9) else (47,9))) else (bif bt v 7 then (bif bt v 8 then (46,9) else (45,9)) else (bif bt v 8 then (44,9) else (43,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (41,9) else (38,9)) else (bif bt v 8 then (22,9) else (0,9))) else (bif bt v 7 then (51,8) else (42,8))) else (bif bt v 6 then (bif bt v 7 then (40,8) else (39,8)) else (bif bt v 7 then (37,8) else (36,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (34,8) else (33,8)) else (bif bt v 7 then (32,8) else (27,8))) else (bif bt v 6 then (bif bt v 7 then (23,8) else (11,8)) else (bif bt v 7 then (9,8) else (8,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (35,7) else (30,7)) else (bif bt v 6 then (29,7) else (28,7))) else (bif bt v 5 then (bif bt v 6 then (26,7) else (21,7)) else (bif bt v 6 then (20,7) else (1,7)))) else (bif bt v 4 then (bif bt v 5 then (25,6) else (24,6)) else (bif bt v 5 then (19,6) else (18,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (15,6) else (14,6)) else (bif bt v 5 then (10,6) else (4,6))) else (bif bt v 4 then (bif bt v 5 then (3,6) else (2,6)) else (65544,5))) else (bif bt v 3 then (bif bt v 4 then (65542,5) else (65541,5)) else (bif bt v 4 then (16,5) else (13,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (12,5) else (7,5)) else (bif bt v 4 then (6,5) else (5,5))) else (bif bt v 3 then (65543,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_2:=stops 2 [0x24b90e8c021190e8c0]
set_option maxHeartbeats 0 in
theorem stop_l_2:LevelN true stop_T 2 stop_d_2:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 105 [0]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide+kernel)
def stop_x_2:=toC16 stop_d_2
set_option maxHeartbeats 0 in
theorem stop_n_2:2=stop_d_2.length:=rfl
def stop_d_3:=stops 17 [0x60e49c010f9d37cc4,0x1108a001063301c00,0xd000830dd041100440,0x80928cc07022000892,0x1c49661021c4226,0x90e9000b7081a617e8,0x41a01ba1243a400d2e,0x43a401dc5d14838846,0x59143892dd18411e12,0x4794]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=2) (nx:=stop_x_2) (stoph 4 105 [0x124092]) stop_cfg stop_l_2 stop_n_2 rfl (by decide+kernel)
def stop_x_3:=toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:17=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 105 105 17 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=17) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 40 [0x28d0819045430208c6,0xbe6a0216934b910111,0xd04082d320d4082d29,0x418fa4d404105a4f9,0x3c08d14e40418844f0,0x78cc0901e041022520,0xb80e8003307648000d,0x603911001981201826,0x240006021df48020c1,0x20c60208900018124,0x1045c90220008d2e50,0x1df41110034739020c,0xcc0830410d20908002,0x400008844e80008fa4,0x6c844111000dd0411,0xa401060823841020c1,0x47800411403c0820a0,0x319939000224b3a110,0x64e4007d633272000c,0x9060411269c800d246,0x1e127a072041821833,0x604d1cac0830d96c63,0x4186e82328]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 12 105 [0x248124092048a4a092,0x148]) (by decide+kernel)
def stopd4_1:=stops 40 [0x16b1980e8c87849cc6,0x71a5c880928c041120,0x41072208811089a208,0xe8e40dd6c38d20dd0,0xbd32827ca487482149,0xa60039226e722208f0,0x204f801c9318725dcc,0xc8784a4c6002523627,0xcf1a594611e004a4ca,0x38d2e40820c61a30,0x8f0010720479384a3,0x8382fd10440092cc3,0xa68105b841d21100b7,0x6e1a617e6505b841c1,0x17e8205b8958699941,0x860490e9200811a1a6,0x1c6974844023ba8e38,0x8ba43a48071a5ce902,0x1a90e90428f34e8c60,0x990e8e40921c3a4102,0xe908806c8490e9041c,0xfb643a39037420]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 15 111 [0x89fff2049a48124692,0x8125ffe5]) (by decide+kernel)
def stopd4_2:=stops 9 [0x20490e9041e190e8e4,0x214591c11e1073a40b,0xc174650608d8ba393,0x90e8e40dd90e8ca08f,0x8f90e8ca183]
set_option maxHeartbeats 0 in
theorem stopl4_2:stopL4 stopd4_2:=stopg4 (stoph 7 118 [0x12552093494125]) (by decide+kernel)
def stop_d_4:=(stopd4_0 ++ (stopd4_1 ++ stopd4_2))
theorem stop_l_4:stopL4 stop_d_4:=(LevelN_append stopl4_0 (LevelN_append stopl4_1 stopl4_2))
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:89=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 105 105 89 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=89) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x573bb822b884c224ab,0x9395dc037cae4e304,0xc4269ce55a72822bb8,0x9df47178ef6373bc8f,0xa4ec7811c573bf8e2b,0xbcec000854ce400093,0xacec000872cec0008f,0x7cae001bfc8ea00093,0x208822a04f84219983,0x8e654001062a0ca800,0x30234d101924181041,0x8a81048c8a0234f0c7,0x82081924041093c324,0x899140411212a750e6,0x6490a342063d15020,0x8a2a041b0228222082,0x54103484515146840c,0x686339508882081944,0x69e809306c08a08894,0xa5041032480820a]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 11 105 [0xc9ee60491bf3324da9,0x8f]) (by decide+kernel)
def stopd5_1:=stops 40 [0x4103e4f41e30d80e6,0x106c098021e3081924,0x6c08a020cbb026030,0x6c092020c6b0229081,0x486a20836049078c20,0x6020cb930043c61b02,0x21f8a601c208206490,0x506070820819601808,0x10634b9300418d2e4,0x1020c69140418d2e44,0x20b49e9093b4206452,0x5a4d404105a4d22808,0xe8a10a820819140410,0x901063533d01040c42,0x5041032285ce082064,0x30c7a020818865141e,0x50c7a27782087a023f,0xb4c03741040c980234,0xe80831fa9e80820621,0xe80821289e808fdc31,0xe81be1031e80830a19,0x5220821e81030f39]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 14 107 [0xc4988a09fff091a121,0x425]) (by decide+kernel)
def stopd5_2:=stops 40 [0xc1129806682081930,0x2063d0a4c2063d0104,0x1cf3900020fb390a54,0x4f33b00024f13b0002,0x4f53b00021853b0002,0x20e490006fa0338002,0xc38e60830410e50008,0x1e0580f40836c53806,0x2082c292000468a76,0xe0411243d10104490f,0x2089404182087a0429,0x50001040894a033400,0x490225280cd000922,0x3c08224ea3c24e5b00,0x2080820876003980ec,0x180ad25000124f89,0xe61826a08ea1350457,0xa000c0581280830410,0x210005810c00097604,0x4001980ec0008d6043,0xcc07]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 22 113 [0x81209b720494ba72e1,0x255e6149895e4af8f9,40]) (by decide+kernel)
def stopd5_3:=stops 40 [0x1030580ec0009e0cec,0x93dcec049ef80ec,0x1804b4ec0028b80ec,0x16014749001e058124,0x1229222000b024800,0xd960003012e4a0002c,0xc026a0821d80060209,0xa820894001af180822,0xc86220030104580609,0x8400046972500011a5,0x100041172c00011a5c,0x2003472b00023473b1,0x15221d3b1100043c29,0x8d2188800221d490,0x2890800d78208a2420,0x821a5121000413b,0x4110c000821aeca222,0xb00020842e8610a800,0x305541043b00023533,0x8210ca18007941044,0x1077d240008fccec00,0x2089200043be720004,0x27c8]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 19 119 [0x1492692449a48c5f26,0x126125349024b1f9]) (by decide+kernel)
def stopd5_4:=stops 40 [0xe8208940f480041104,0x22880010421b4a0006,0x47ea76220008364,0x14002088200047ee76,0x822480011aa844904,0x761e0cf041124005d2,0x76000df08760004286,0x440010470a200083ce,0x80024839321e041124,0xc104491100c808228,0x822501060821c8002,0x920004105052808f00,0x44a67600046ae18a,0x2c33276000df30760,0x91993b000618248920,0x1cec001b2332760035,0xa480013c29d8006646,0x7d6092248001126862,0x4910c04913ecec00,0x73b00024842e8610a8,0xd8001243f949000278,0x3ca0922182aa0921,0x4908650c]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 28 129 [0xf131fb72c7e6fc8125,0xa4dfd2713e98f92a6f,0x92450491245244934b,0]) (by decide+kernel)
def stopd5_5:=stops 40 [0x1810490ec0009e24ec,0x4843694000dd049128,0x78b3b01244fd3b0002,0x12449000278d3b0002,0x21d80011fd9d800d24,0xe9d800127f9d829209,0xf9d85d60921d80011f,0x41d80049d21d80011f,0x4ec0830490ec0092,0x294047800491280009,0x880021834900024828,0xa8062a483020a81d8,0x41503b251e0541243c,0x81504901502ed3b052,0x4f40ec0443f40ec447,0x4e58ce0830540ec002,0x1e08ae003cb48ce002,0x4d8e64400365b20cf,0xc89d830208784ec083,0x750c08209139860413,0x35ba475000dda4]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 13 139 [0x26dc8520928ffc4292,0x4490]) (by decide+kernel)
def stopd5_6:=stops 40 [0xba085b52808f0148ea,0x412140037437cea001,0x1ba082e50a440037,0x12809d810608364ce,0x412819d80012019d80,0xa0e760a4825053b052,0x80a760004a12760004,0x1be67000dfd0670004,0x24e7304182706700c8,0xa09d48b21e0483003c,0xb3b0104a8a09d47810,0x73380022973b000250,0xd88823c00242806412,0x418250f3b020c12869,0x4a2294000480e760,0x10f408f00f26750478,0x83981041c212435d04,0xc6023a826f0178d870,0x75e02f060f1e03a45a,0xc0e1c0748c0ebc07c0,0x10ec07a17782c0760]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 19 130 [0x234202380240202402,0x604048840489e02440,0x981247fff9ee04]) (by decide+kernel)
def stopd5_7:=stops 40 [0x58208760c041062530,0x60208940c043be788b,0x920f1180820e4c05ac,0x2e46058c60208908c0,0x8c220469722208744d,0x41072e4c010cd9a5c,0x41062514840877cd5,0x624d2280820e348a42,0x98ef9e808fa49d0410,0xe820888822112e4128,0xa9e80836420e451106,0x692020839c22808228,0x5041073a4901041c1a,0xf1250410e41250410e,0xe359106eb634de546,0x699ccd8738358365b,0x24ad8a76c39d1ccd87,0x14c8b79d81ba0871b4,0xe2724f110825173b01,0xe5c717808305d1d81b,0x92825193b1]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 44 120 [0x99c8126118ceb02482,0xf12fc0940094007b35,0x49481005240940203,0x25402580208025402,0x38fcbcb9bf7b812c4b,0x32c0972d37f2c0931,0x630409700960097]) (by decide+kernel)
def stopd5_8:=stops 40 [0xe270a463d036de64bc,0xce6181c250e31850b1,0xac13e35650c7291893,0x4e32839c1ac5070a79,0xf428382fcf428f022,0x7473141c1a673141d2,0x286384f8529431ca0e,0xa650224d84e309f35f,0x4f9408934c27c334a1,0xe908a04f941c17e8a0,0x827ca0e0d341827ca0,0x71789ac13e5073a41,0x42f131ca0ae9789aa5,0x74d309f51b28699119,0x7d46c88ca20613e514,0x67a04f9119451d40c2,0xa756a0838e6281b66c,0xea081f228f41411212,0x49d4784a4b62000d94,0xe91c002f7e1cc78504,0x5e9cc4ae17a5712a85,0x618]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 9 152 [0x136fcc4cfd9e41246]) (by decide+kernel)
def stopd5_9:=stops 40 [0x8985e9d401e6c2f4ea,0xc817a670079d2b880,0x5e8439d83a617a571,0x22c817a67004092b80,0x23c005e9d410617a57,0x23c2f4aa08f0bd2b8,0x6ce17a57000bd2593b,0xa04d4515c2e27051d8,0x61826a28ea0030b0a4,0x40830828e60025210e,0x724a600186284dd2,0x3c50d89d8004a4b19c,0x5213a880051f3a83,0x94b833806429b3388,0xa1b149020c5383380,0x78520c00f0949cc880,0xa46571e142827522c8,0xa641d828254504eac8,0x825267094a0495c004,0x92b9104780148500c,0x834]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 22 154 [0x1f2259b7699f0248de,0x8a4bc09204920c9413,0x964]) (by decide+kernel)
def stopd5_10:=stops 40 [0xc23c02929d401494ae,0x716b1828ea52779f25,0xae09f1c925c725e84a,0x8ec0b57a52b9e8c2d4,0x9ea4ae7a71c570a90e,0x184247280083892483,0xc49c22810708249204,0x3a49020e0d32492041,0x48f41250848e508389,0x4cb1e2b102cae369d8,0xe9135e455bd58de305,0x4a068e2786cd4a424c,0x1e53a389e181c21267,0x6a888847c7288894e9,0xaa823e1c8a2a081f2,0xd281680ae5422211f2,0x7c72beb1e0e920fac1,0x6be3b1f7cb072852b0,0x706338f0608938ce07,0x103c]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 7 157 [0x2b4ededd5251f]) (by decide+kernel)
def stopd5_11:=stops 40 [0xca0062d019ca85c487,0x487830a09c600207c9,0xb040f91072fe082032,0x561da29a57200c2866,0x83a88076863a862ec1,0x93d03b437c3983b437,0x78840f90bb3d14040f,0x788b49a5c698c081f2,0x6b42081f26a840f95c,0x7082d22ba6a841691c,0x7ca959ca105a4f9cc,0x81f26a840f952d3942,0x8a5e5a8418b2c6a900,0x778ce9d8114c4b50,0xa0141d4400071a0428,0xa7c21ca0140449d419,0xf0408938cdac216a00,0xb10481c6750034b2ac,0x200038cdb50a1831c5,0x202a0ae00a03c4ec]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 10 107 [0x272e03700368036856,0x14200e40142]) (by decide+kernel)
def stopd5_12:=stops 40 [0x82256bd68de20318ae,0x31476489ebc2b4aea0,0x304d541d426aa0ae00,0x80282c860050597250,0x41aec832200a0d20d0,0x10e600a02043a4801,0x40839d82d6a0ae0835,0x23c0283a8029995c01,0x1350bb2b80281413a8,0x6a176750018582ed28,0x8734200582ed0c182,0x8ab08308176730028f,0x344780186bb20626ab,0xa9a32d100186903135,0x21d21003020e488609,0x6558418c0871801810,0xc91220069720626a1d,0x1cc1061171c60020e5,0x20c00710e9cc007847,0x41843463800838d]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 15 162 [0x95195395392b7779b7,0x14a4c8253e41249f20]) (by decide+kernel)
def stopd5_13:=stops 40 [0xc014d4ae006d610e5,0x1841847063800839c2,0x41c17e921e082827,0x640839060010748490,0x1259568823c00440c0,0x801831c73004e12ac0,0x33c3a81cc10630653,0x6d3b0e6202260030d,0xe6c87b619cf63b0ae0,0xc63643c38c700386c4,0x1331f21e0af31721e1,0x8e2b823c00e32f21e4,0x8f0038ca7b51c573d9,0xa5e41d801edc21cec0,0x20e3d023c03dc9d400,0x537085aa0a8e2d87ac,0xf75842425421f658f1,0x965421f620b2425421,0x1221820d20630bccd1,0x8104043a423020e109,1]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 20 132 [0x8405286fe5c80a4093,0x600520053040530052,0x9702948e3f4604]) (by decide+kernel)
def stopd5_14:=stops 40 [0x7080bf49020e106906,0xbb1c57041c22424810,0x416e1071a4f7a38ae7,0xb8608e3682dc705f9b,0x12b1c6d05b8e906d05,0x9d19416e3834cca0b7,0x2810234705fa2816e3,0x1a3834d060811a3a42,0x333823434c2fcce081,0xc18683c4d908d12b0d,0xac555415c903b426ce,0xf18ae8c1da570a1d82,0x8061d830df06315cf7,0x6a1dbf0e61b50ed2b8,0x217a9e82d63141d43,0x4a1071cc24aa021cca,0xb18176750b585d95c4,0x94205d9ccf8610a716,0x6286276558b59a23c4,0x53e3021e22d630d19,0xc083a426]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 38 167 [0x31124c6927188b6ef7,0xea9277f2e624824526,0x2904924d20917e89cf,0x2d73336fd69a76fd6]) (by decide+kernel)
def stopd5_15:=stops 40 [0x20e74910c083834d22,0xa3021c630217a9e230,0xe34b8d21c6971a624,0x41cb9d2441072e9098,0xf1c68d612f29f08728,0x699a41820e35211428,0x3463841c69d20c1070,0x85a872fe087a09284,0x708a041c17ee114539,0xe72841ce1d20c10748,0x4730490e8e5081a617,0x473041cf8a73147847,0x41c1a617e920453b7,0x423a39820e0bf7492,0x1243a39820e2f73983,0x9083a42283923a41e8,0x4907a041c1a721240d,0x1d1e81074874921518,0x1ca7a7a0490e8e4092,0x3ed1ce8e63ed1c5b04,0x1e11ce8e6]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 51 174 [0x97dfb4fbe6b26f2292,0x24a2e4242904924a5f,0xb92612092b4d20914a,0xdbbdc8b1fb7b784dbd,0x898faa48df94dfcbdb,0xa492c974ca752]) (by decide+kernel)
def stopd5_16:=stops 40 [0xdbcf4631f2041ce906,0x2863d4398dbcf46318,0xb62127332a44b67307,0xe38fa6b7494fceaa44,0xf5504f05a98ef9237b,0xe8ce0c170e8ce7cb1,0x74659458de82e3ec87,0x8bc2f95431c6d0478e,0x60c8747620b8fc82e3,0xb9f34715c5f6182570,0xa2cae28b74571458e2,0xba338f060ba398304,0xa0e398304a3a39b206,0x43a398a0e2f7399514,0xa3a41b41b321d19cda,0xdc643a3b0bee415c1b,0xc7a43a39906643a3b0,0xe63c6e238e6c921d19,0x1831ce8]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 22 186 [0xb74d9214951e5d32e5,0xba4bdf848254642509,0x524c974]) (by decide+kernel)
def stopd5_17:=stops 4 [0x8f1ce8ca1c362e8e6,0x7cf1f449460ca7]
set_option maxHeartbeats 0 in
theorem stopl5_17:stopL5 stopd5_17:=stopg5 (stoph 7 189 [0x9cb9a40c10a32]) (by decide+kernel)
def stop_d_5:=((((stopd5_0 ++ stopd5_1) ++ (stopd5_2 ++ stopd5_3)) ++ ((stopd5_4 ++ stopd5_5) ++ (stopd5_6 ++ (stopd5_7 ++ stopd5_8)))) ++ (((stopd5_9 ++ stopd5_10) ++ (stopd5_11 ++ stopd5_12)) ++ ((stopd5_13 ++ stopd5_14) ++ (stopd5_15 ++ (stopd5_16 ++ stopd5_17)))))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl5_0 stopl5_1) (LevelN_append stopl5_2 stopl5_3)) (LevelN_append (LevelN_append stopl5_4 stopl5_5) (LevelN_append stopl5_6 (LevelN_append stopl5_7 stopl5_8)))) (LevelN_append (LevelN_append (LevelN_append stopl5_9 stopl5_10) (LevelN_append stopl5_11 stopl5_12)) (LevelN_append (LevelN_append stopl5_13 stopl5_14) (LevelN_append stopl5_15 (LevelN_append stopl5_16 stopl5_17)))))
def stop_x_5:=toC16 stop_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_5:684=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 105 105 684 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=684) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0xe7d30f32bdf443ccaf,0xbc10798629ec09f54b,0x9ec2f9f5c7f0a50f32,0x668799762961e65e87,0x65ebec8fe1e61125d8,0x9c42bf806196e23a1e,0x55aa38fe10a4265790,0x8c1d9c0224ab0cde0,0x9524eee008314eee0,0x4a9677709408eee0,0xdc8b8023b887004777,0x3e14fc1814fc012a69,0x329f84ab475bed8dfc,0xfe0a9e57f0b853f00c,0x5c8f105e047a2e058c,0xc426aa257a718dfc05,0x21c3419fc3615]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 22 105 [0xcbc4e97a304c659c7e,0x671fcd31fa1ffc5b7]) (by decide+kernel)
def stopd6_1:=stops 40 [0x72b780e2b954c84caf,0xaf82a395e9ca37f008,0xdcca7e09ce55beef02,0xbafbe5f12e86297d70,0x5f1025d2fa512e97c4,0x7e017c08dd4be444ba,0xbb127805f022a52f83,0x5572ec3b6015d29554,0xbabf195e6eafc257ca,0xc03e882ac976fca379,0xaba4faade827c8071,0xeb8039c1bc54ae09f2,0xbf2f5f9c7f80f0224,0x57eb2bca95fa4af2a5,0x1d20fc80382fcfc2a,0xe00e7477401c1a6774,0x1be48be7ed1b]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 44 111 [0x194cdbf14c7ef83e32,0xbc9ba5e4d3f27e8c13,0x38918d209b7fc0944f,0x3394e3e458cd18e3cd,35]) (by decide+kernel)
def stopd6_2:=stops 40 [0x6808307e9f824e48be,0x3b1602487e2c041032,0x2c00b01044b00020fd,0x160208b4a802c0491,0xc581be5d9000b01254,0x5000847cec0423e18f,0x724d0005695c0854cb,0xc92c00083fcee04103,0xd2a00092724b000209,0xa40002e4950005c822,0xbe7e06ff22ec10e597,0x18d3b81040c7a0208a,0x302dc77025612fb302,0x9981043b330209d3bb,0xeccc0958ceccc08c1d,0xeecc09584eecc0906c,0xe7710cc08eecc09594,0xf30be04ad25f6604ac,0x14acc2f812b597c1b]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 25 117 [0xbc12492f17ca8a4c45,0xf0bfdf18d6e2cd2f0c,0x92]) (by decide+kernel)
def stopd6_3:=stops 40 [0x1e810449007a041126,0x897cec0008a9cec0,0xe81504b007a04912c0,0x1283b807a04d92601,0x4c00117e9dc01415c0,0xe800e5047700f47812,0x1049880c962a041266,0xaa813e3740020933b0,0xf413e10192c0499f1b,0x518ee7c25a5e8a2be2,0x81822bc1461077000,0xf95efde3f800a30477,0x420254ee56d1fc117,0xea800233950210190e,0x86baa0410d5540821a,0xa9b12ea813635d502a,0x24c20321ca810629ae,0x82064900024c670,0x41831526]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 51 124 [0x79331a5e6fc59a5f2f,0x37bcacc092b07ad93f,0x9bd399b7bcb6049bde,0xb0253feb6b1ccbbf14,0x29297978a4df983]) (by decide+kernel)
def stopd6_4:=stops 40 [0x821019260421a20ee,0x40649810db880c9318,0x544981041019240410,0xb4ee1451018ee04203,0x549813610192610184,0xb104103268084060c,0x422a18fc04183c4fc,0x8d90063d8104401934,0x24c3062a680824e31f,0x518de04f83062a6808,0x127863b81268c6f2a0,0x30518ee04123064d01,0xa31279dc20608ae10,0xd0418ee0a304103268,0xada5f020822e19341c,0x4a9dc08584254ee04,0x26378214104a9dd101,0xd0c5f2a04103268a81,0x20819141110418ee28,0x431bca81060c545950,0x541a41bca8a3]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 55 128 [0xd6cf7564f7979a5e62,0xf2b15a5f6f61d7d87d,0x9317bc63024c29f72,0x7048a4c5ec8209b14c,0x249124a5249992f]) (by decide+kernel)
def stopd6_5:=stops 40 [0x2260c9a2a11104190e,0xc18a8b020898322808,0x40c9a0214d2f81260,0x13097c14a0831dc701,0x20d80f6041035a4d01,0x25c1040c9a06c05b0,0xa020d80fc04103164d,0xf4081b01e808206c09,0x260301040c9a020d80,0x60082065c9a0c04103,0x9081040c9a02081972,0x8206349a420410322,0xc7840c9a020818d228,0x96a6828a082064d010,0xa0208187b534041030,0x2061614d010c6840c9,0x81934041b210326808,0xd01040c3e29a0f7820,0x404103268082061874,0x410326808206dc9a4,0x3784d08020819340c9,0x410]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 82 140 [0xfc0931024a17485d25,0xbf557e452982412b4b,0x2652462e248e4a1234,0x4a5f96928923498b59,0xa24a49448482409c48,0x2294a62fb2aa5d3e90,0x6b28482412d7d84241]) (by decide+kernel)
def stopd6_6:=stops 40 [0xa082064d01040ce134,0x218f60410304ea6810,0x115597c55218b60455,0xf10a820c6f020f92f8,0xf173820c77020c42e6,0xb020c4326f0f2820c6,0xf360c30e7b06cb60c7,0xcfa0dd0418fa4ef045,0x2897c60608be041886,0x6f862f81061073f011,0x1f452208be0c3ce5f0,0x97c0830449f419a083,0x950c5f149862f81156,0x248212c00083bcec2,0x1620921f8781083b80,0x76000490ec000a91dc,0x459dc0a83c3b4002a0,0x210d3b802b795e0010,0x219f3b400]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 44 184 [0x4c95c85567c1294241,0x7921f61219239092c9,0x9a428954b261369c48,0xf31953102452124b7c,0x27eb78c2]) (by decide+kernel)
def stopd6_7:=stops 40 [0xfe0011139dc00c14af,0x836cee00ae2579768,0x10008225800a54af00,0x1e2760588004912c0b,0x30477000422a760004,0x102580010440960017,0x9203b8036407700049,0x17287100009021c02,0x119e006023ac0024,0xb8822bd10004112584,0x3c0a81da0015248960,0xce0098ca70540254ed,0x5a9dc30208af4401b1,0x3395e0011329da0010,0xe042de578a4822bc01,0xe0009074ed0008c1ce,0x5780042da768005b0e,0x20f9da00bb4af001be,0x18495e001]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 36 190 [0x2b72d6dca537fe4fde,0x3b266b66c943cb91bf,0xf3271fe3ff48ce8c95,0x1af913373e]) (by decide+kernel)
def stopd6_8:=stops 40 [0x9e0087caf0008ddced,0xced000871dc6160011,0xc115e0049caf00082b,0x40022293b813a2bc20,0x578030d2bc0024213b,0xd0896000580fc00ae6,0x58001041614b000218,0x800104dc9600880822,0x2082629200bc08224,0x200082268781043d00,0x409d4b000428208962,0x190239802ba95c0010,0x2bb95c0010849cc0,0x920b0a580010c6a44b,0x26e4b004404912c000,0x4912c049022cfc0009,0xf00024813a96000850,0xa7b0c0822f81240b93,0xa08e6159a4571e0418,0x8de4e6003a]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 54 196 [0x93b7fe67f2e063056,0x8190266f68c9a5c0c7,0xb6e065806500649adb,0xc0328f0190266b7c9e,0xf00ce00cd130330032,0xf8d6f7930330d6dc0c,0x5bcaff780d10bf]) (by decide+kernel)
def stopd6_9:=stops 40 [0x8decce2550008ce,0xf4a3c08f63c08584ee,0x8ee00095e4ee149045,0x2b880558004951e880,0x4670c88004670037d,0x2f880004102950015b,0x5676000433e76000df,0x1e57000460a7700044,0x908cee00087ccee006,0x8abcec003ea08ee000,0x8bb4be0008dfcec000,0x853c08ee447811ec0,0x23a820c117c0049cbe,0xb3b80020893a833400,0x704770057d2b800257,0x50008ce00afe57001f,0xc04112c0008684ce17,0x38092a00701244b001,0xbe1cc0180239804a,0]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 57 202 [0x8d6e5e2b7378d657c6,0xf5bc697657c6f1acaf,0xb81a6101a478c99a3f,0x81a601a2117f281a45,0x1aa5b81a85adeb4ac,0x1ac5bdbc06b16f]) (by decide+kernel)
def stopd6_10:=stops 40 [0x5c20208ae0020208ee,0x84a77005812b810bb9,0x2d25800104b4960004,0x1dc02502b49500049,0x1808ee0180ae000b,0x19c0012e3a800c0475,0x20892000468ce84001,0x12c000821849000658,0xc001042c9604b80041,0x104c096220008224,0x96000580ec001301d8,0x600180822500060208,0x4117250001045c9,0xb00021e13b00023076,0xc84001044b000221d3,0x821a4b210004110,0x10c7844b000208690c,0x4b52c0028a08225800,0x90002083da96000410,0x82073a48006bc1044,0]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 136 213 [0x7abede035c8ffc4afe,0xd83c06b9614f95f1f9,0xdfeb01b20bb01ae780,0xfe3fefd6dcdfab1ffb,0xa01b801b62bcc06d06,0x8af8feb2f8f81bc01b,0x1c401c24bcc070006f,0x301cc01ca01c801c60,0x37c03a86ff03a0039c,0x6d9e03b403b003ac0,0xec00ee0c07580700,0xeb3bfc0eb00f000ef,0x301e801e60ff980dc0,0x60384afe603d803d4,0x6037437f3fe07c807c,0xffadb9bf6fe07d93fe,0xe06f0bff3febff3fe3,0xf35b703f854c0799df,0x22dc10100e5010000f,0xa01cc020802067810,0xec041c041803b88f82,0x848a983042003]) (by decide+kernel)
def stopd6_11:=stops 40 [0x106c844b0002a4112c,0x7c52c1ef0008225800,0x900020830e96000410,0x413b248002841044,0x408b4b000678208960,0x12c001920822580010,0x2c00082784b0800041,0x4007810449000208e1,0x8002089200041051d2,0x4112c00082048a488,0x21d8001040b94b0064,0xaa4ae0008aa4ee0008,0x5c4115c009a411dc00,0x23573b00024273b0,0x460315240009b18490,0x45a58001523096000,0x94b080004612c0008c,0x5c0010cc9dc001180b,0x3b00116823b800cc9,0x92c097000922580925,0x8001241994b0002485,0x120cc9d]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 105 225 [0x5b7042c0428b703e02,0xb821c1bf0434043057,0xf04440440efe6fcdad,0x22401fc37f03b08f9b,0x2a022802266b6fadb8,0x39c0458d6dedcdf82,0x6e6045c37e08905f3e,0xc0f400f01bfe3e0741,0x10c155ff37e07c95f,0x808d008c82c1160118,0x11d011c00ea2dcc08d,0x6979bf0464045cd6dc,0x2f35bd882ab7f1bf16,0x7823c020e5b9811e0c,0x24278c2f0480047c1,0x24658c090960fedef]) (by decide+kernel)
def stopd6_12:=stops 40 [0x22d04912c0008664ec,0x24d3b000248b069600,0xca58b0a001244b0002,0x431e912c000921a,0x2412d4b000a2824896,0x912c000920f6a58001,0x24818a96001af04,0x9225800106ca44b,0xe960004907c52c1ef,0x2c01281244b0002483,0x33c1244b000249d9,0x904912c00092045a58,0x3c258400024896000c,0x225800124709600049,0x25800124d096220009,0x8002481729600c8092,0x81501373b00214823b,0x54b00021833b29502b,0x600054a8258001500c,0x2c01281504b0152a07,0x40002a09600054022d,0x540254ec3c0a81d8]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 66 292 [0x52d8a5f2a6c53114d6,0x14be2f26d262f5a4c4,0xbeafe5e2f788be279b,0x97c42cd2ff5bc5f114,0x5e2249a4ade2fade17,44]) (by decide+kernel)
def stopd6_13:=stops 40 [0x1500b94b110005412c,0x4031023b802c395c00,0xee000868cea018811d,0x11cc01624ae004ae08,0x674ee000ae1cc0030c,0x22c8700a458ee0008,0x119c00127d9dc880,0x8c79dc00110b99c42a,0x8239800a2d23b8006c,0x823b80023f93980131,0xe504670aa822b800aa,0x4fe277000443267001,0xf3047700a425a77000,0xd96c77003810477007,0x26c93006c30e77000,0x2c11dc013e411dc880,0x4115c0060411dc016,0x848a4c00f020c54986,0x19c3d200119c001062,0x1fd411dc00ac41]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 64 325 [0x8ffc0a700a580a69e2,0x20a796b7ac1fdbdbd6,0xbcd662e7de6f31b273,0xe4be7c6336f60540b7,0x60e41500b661661e4b,0x7b70548b70544f78ae,0x444f3e7b9054c0548b,0xf02ac02aa02a85b9cf,0x1eb2b67d905582]) (by decide+kernel)
def stopd6_14:=stops 40 [0x14861cee001b348ee,0x1490b4ee01490acee,0x5000dd047700c948ee,0x7000443675000dd047,0x100041b28700049fa7,0xb823b80020d90b9439,0x42f39801a48239803f,0x23380027f93b8002,0x2653b0002157338414,0x2673b800226b3b0002,0x208ee0128f02498002,0x10b795c29208ae0029,0x23833b000226d3b0,0x258d3b80174823b8,0x7820953b8f067823b8,0x486276000483a7606,0x98004950004ff67700,0x79d8226001784a8808,0x995c0011599d800111,0x882398021a82398021,24]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 62 343 [0x49f34325eff158ac5e,0x14d1ca8ca9cd2c9512,0x6effeb26cdbf852569,0xf94d9f18cfbc5f5bdf,0x39f52cd88de2dbc7f2,0xd635bcadbcafbc6b7a,3]) (by decide+kernel)
def stopd6_15:=stops 40 [0x3850008ce4370008ce,0x4ffa771000086e52a,0x42da7600048727700,0x41be77000420e7600,0x1c0079cae001be5700,0xc40064048710000b42,0xc00e1c11dc0074c11d,0x220009c21c00bac11d,0x22ed3b80027017287,0xf024980137823b80,0x483e76643c08ee44,0x4612770004b1e760,0xc00090ecee00612570,0xe0008ddcec00090f4e,0x1dc0087cae000887ce,0x19c61600119c00e241,0x9d990104a9dc716001,0x1dc0012c99d80012c8,0x9d80010579d8007e41,0x10939dc001043]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 64 356 [0x3e57de562f595f1bc6,0x7c29a592fbe9317347,0x6fe3d9b72a39559f02,0x30a6dca9e4be3b9aff,0x7bfdeb1fcfbd6f7ade,0xc5f78d6e45d78c5eff,0xcff]) (by decide+kernel)
def stopd6_16:=stops 40 [0xdd9dc02415c0049cae,0x477220190121c0010,0x4e8ae083045700083,0x3f608ee0009654ee,0x8ad4ec00088c4ec,0x56e08ee003fa08ee,0x78004770005a02e50e,0x42827504780047504,0x4b2e7600048427600,0x61a57000461a7700,0x95ccee00090fcee,0x9664ec0071a08ee,0xdc01674ae000966cec,0xcc0110411cc00d9c11,0xe80967c21f800e3c11,0x53d813ff97c37a0821,0x9102081329a0de820c,0x17c1be1325f2d0822f,0x3ecb51270992f8d741,8]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 71 319 [0x47053cf7829a133fb7,0xe4f924f9b705bc05a4,0xbc9b20b500b800b79,0xb889b36f9f36fc14e,0x1683de0af00a980b90,0x50c4b98ffd605cc378,0x905c005d4056405d00,0xffc605b005ac051049,0xbfbd2ff58deb1c9568,0x6b7f02ec7bfc982ec5,0xa9094]) (by decide+kernel)
def stopd6_17:=stops 40 [0x5e0867c41da3aa20a7,0x83b4107d88394c1441,0x21075c00882bc11a68,0x410424b0810833c60,0x829c3b46f0469e57a2,0x28032bd13610739318,0xd04202d4ee04886578,0x1da4ce20af044ca20e,0x452bc37c415e085b44,0x57883b410e1077024,0xbd0439e5a893882bc1,0x430a5ec028fed83c4,0x7a08204d9f81be809f,0x5b15e14a0821da7301,0xc63004799c2672ec29,0x41041a53f09c580235,0x22bc99ed1763015a3e,0x1a88]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 48 189 [0x4edf5f6be7b9f11bd1,0x5e04d5d9e67cf705dc,0xbc00bb9ef7bffffd60,0x6030c0304235bf9ee0,0x41020c06a00bc80bc8,0x3c06b9af5b5976]) (by decide+kernel)
def stopd6_18:=stops 40 [0x12dc78f015e6a380af,0x84ecaf041d65f6009,0x3010759f43012d19f4,0xac6070823ac6403976,0x67a024472f860213b3,0x67e02082327a02084e,0x63f82081667e020823,0x43c610ed041071ec6a,0x7412ec07c8c0580f90,0x80ed046b01bb081603,0xc1980b91980bd1e309,0x769a882c076828d80f,0xb4bd145c05e821e3c0,0x80244f5440b01eb804,0xc04b8f904103acfc05,0xc20821da30104ec988,0x4113118082075a701,0x4c460708208948d78c,0x4430104]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 80 145 [0x2f41bffffac5e4e36,0x6d804a00499e0a3fdf,0x12c01b8012a3ac720,0xc0260f01bc012e01ba,0xcba6639037c05f005e,0x5f8038005f405ec331,0x4c0e200990c07112f0,0x6039405e4026805fc,0x301d4260c00dfe073,0x3b0060403ac026c05f,0xa0be86027006086390,0x3c0308030631c81dc7,0x5b1c830a01e002fc01,0x18701863]) (by decide+kernel)
def stopd6_19:=stops 40 [0xc0234b8dd0410744fc,0x208d2e3e41041d15c9,0xf110208b931046971b,0xa390811a3741041a73,0x21af041115840820d3,0x8104ec8ac24ed086ec,0x410d22a0820cd9f90,0xd7645410419b348e22,0x85cdd2150410dd0410,0xe0821da08d4cbd0410,0x210c9ba3ca0821ba5c,0x1041df3d411f997a08,0xe8f482086a821df2d4,0xcf90dd0410f90468a5,0xea2041b21115041086,0x821aa08fdcbd047ea5,0x421ea0820c49e820a0,0x7f9f827a0821f808d5,0x6f842f410a197a0820,0x83ce5e8]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 98 159 [0x2006241ff20620eff2,0x1e618bd0624062806,0xe52e5f8312031601e8,0xbfe12063003ecf433f,0x45a0c480c70bfe16ff,0x1fe014e01fc1ff831,0x20152020001500320,0x20601560154020402,0x5f820a015a02080158,0x4c191018c018301061,0x192015e2a08486041c,0x93020c900850058098,0x194010c010b00b101,0x802cc043402c84c193,0xff060447bbfefe6043,0x16a2608800ca813ffd,0xefc11400b61df82260,0x8a805b8]) (by decide+kernel)
def stopd6_20:=stops 40 [0x3941043d110208e115,0x80820e3d41042753d0,0x410e50920b5041071e,0x410f91a90410fc1630,0x36cfc0410224f90cd0,0xa54217a52610bd0410,0xc115e09694af8091dc,0xd3823076177822b8bb,0x8de1be60bd044a65ea,0x501a5b820c77877405,0x35db08d97d8a03cbb6,0xe589f44d8b1ae8815c,0xdb621727c855b13e24,0x31e5d9c08c79770223,0x8f2b627cb9db15e1ba,0x695e0a04caf6c4324f,0xd696e2c2b5657ad48c,0x1b2]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 74 278 [0x54c299ad969cb06582,0x65cf78f082ee52ce3f,0x85018011fabbf06600,0x32c04194018e018b01,0xbbf061804604fdf478,0x711e0cd0983321774a,0x8cddcea986d77f2c18,0xf5ad66de530c7cdccc,0x81b1bc090008f964d3,0x19b019b3de8fdc0a7]) (by decide+kernel)
def stopd6_21:=stops 40 [0x2a3f8f4b625d6b477,0xc6bb621b2ec375b177,0xb62bc1361c7b220d96,0xeda064bd6c34e5f40b,0xe5ec0db62dc415b12,0x6e89b3835e0747f6c2,0xdb04396ad8716cd871,0x24bb0cd6c5d8b1b629,0xb781f1fdb06d97cd82,0xe08c6f8211fc754314,0x925504f0cf1594232b,0x86e86f9761ba085b4f,0x71bd04a2fa20dd046d,0x3f0114c85a9f808364,0x416a62677023910b5,0xc128097a082d45bcee,0x2210457110822b]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 53 412 [0xf827da629094ac9393,0x95364d8ad53964ed53,0xf327c9f9396449d53f,0xb0b27d25172e8d98f9,0x4c827ccf9055209e4c,0x15ba69c]) (by decide+kernel)
def stopd6_22:=stops 40 [0x278774138fe09124af,0x3cdf5e15f0523b89e8,0x820ff5af3f056c13c3,0xc9bc1bfa09f04a125e,0x10e706f4158ee40109,0x48965f0210d0953b8,0x4f0224eb1a904f0ee,0xe3f010608e3f20b47f,0xa3b810e0d33b810958,0x70bf2f8128597a0873,0xbc494115c24a08af12,0x77041b689e7e0244d2,0xe14a87a95cd829d6c4,0x3cc294a15f28e143cc,0x630a16630a16f28a5a,0xa50d12f08a12e51716,0x2918b62810b1e]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 53 356 [0x7034a02cc034a147fe,0xd30137ebc606780658,0xb833e032e781a701e0,0x92e0d000cc1ef06987,0x6e9cb83420332260b6,0x7fe0d49e960d400cd1,0x5835803567aae5ab97,0xfc1ad2d2f0f835607d,47]) (by decide+kernel)
def stopd6_23:=stops 40 [0x429c5e4a14e4d250b7,0x5046cbe282325b1729,0x93e6be50af4450b1ae,0x53c9f282ba5e8a798a,0x1942bc27ca6835c27c,0x282ba6e84f941c6f11,0x29d8d709f9450d709f,0xa79ae13e44650cf09f,0xfb1af28a0a79ae88a0,0x42bb2d46fca16a5053,0x14e5055c97105284b9,0x1478739423329c6aca,0x65e9029a0d75b31fe2,0xe5285b2228e0d72829,0x2dca15e96a38250b50,0x28f0e71f5285b941f3,0x6a50716c3f250b7085,0xa0579]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 43 430 [0x1b55da1b7df65a9d46,0x531fd5daaedf4ad564,0xb97634bf4d2c83e6b4,0x3d67ea90fb241e452a]) (by decide+kernel)
def stopd6_24:=stops 40 [0x429ca0dd96e5021cb5,0x3f650b72846a538b19,0x25d866942ec7f4a16e,0xa08e97a5036cbe2811,0x4a12e3d250975b51fc,0x3283424b8ba9425cac,0x1ae520bcb72373850f,0x5829c294a14e13e70a,0x91b94b479c18942dca,0x85bd2285b04f94b46b,0xb62834659e22859e22,0xa942dca41996e5046c,0x287265a84f942c6bc1,0x435ca41c92f06e5097,0x72372829e6b84f91b9,0x9cd7ca14e46e6be50e,0x28b6e5391b945b73]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 41 433 [0xafdf4ad8cd2edb7e1f,0x569aa14606d8560db0,0x787c3fefb6f53d550a,0xfd5abb55836e7aaed4,0xc9da0db91]) (by decide+kernel)
def stopd6_25:=stops 40 [0x535e0f4a12f0765097,0x52829e62a6b84f9431,0x412ce0fca1668a250b,0xe5211497843284b948,0x284bc24942dca42396,0xa1b09cf09a509784b,0x27942dc214a1b09cf1,0x13e5053cd7282ba5ac,0x9f0c9286b84f8a792e,0xe50bc4b709f28e0d70,0x39119429c27c214a1a,0xcd509f2838d628b725,0x427ca0ae9ae13e502b,0x4fc4286b84f9415d35,0xf851286b84f94dc6b8,0x8ca1ae13e50bc4d709,0x26384f9119431c27c8,0xa16f0a650b709f28b7,0x7f835c81414f35d6ec,0xa0a]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 49 440 [0xb290f907c3eaed961f,0xedb7eacb2e121f576f,0xdf43ecfcbd21f294d2,0xb22824524a87fd56ab,0x3d0f995a24b687edfa]) (by decide+kernel)
def stopd6_26:=stops 40 [0x2a8a79aeb765053cd7,0xab2879c2b942dca4,0x12e50afcb5283265a9,0x8102798ad9425c644a,0xf0b650b7859285b902,0x825a9414b2d4a2d996,0xe17ca16f0ba50b7285,0x24b30cd2859c30942d,0x9411d2d4a06d96c502,0xa16eb6a50b7285865a,0x5866ea2af5522b87dc,0xd091e2eba88fd41125,0xa3af57c29f53029f50,0x1fa97157a86157aa55,0xd410b1dba8d11f0b51,0xc637ea8c5722d410e7,16]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 35 441 [0x87c3eaedb63f32b4fd,0x838c264294cb5b43fe,0x34c3feabb41fb43e2f,0x16838e47efe3ce]) (by decide+kernel)
def stopd6_27:=stops 40 [0x6194fa868cabd588ab,0x1e8b51633f55c29f50,0xca37ea15723c41751,0xbcadd438ae21ab419f,0xab8671bf504395ba82,0x1ff2af54359570d3a8,0x4f887fcab1ff34478c,0x9245f14d922f87fee1,0x28254ee1cd0c28ee12,0x9851bc10a28254ee88,0x10c28ee0c2ba28fc54,0x2ba291c550da18de11,0xa2f950888614872a0c,0x1145f0528614770a68,0x558a2f82062c293426,0x17c60628be0f9145f1,0x86147e14d862f89445,0xa5]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 22 455 [0x71cbf47efc81f6f7fe,0x9f107c13048d1a]) (by decide+kernel)
def stopd6_28:=stops 40 [0xf419a1851f452228be,0xa2f832de97c1850449,0x2147308e86147e1568,0x8f0a3d800a10939803,0x547a20a3b8524517d2,0xd800d94ae201560052,0x9c32200519c0064c51,0x20005040a540056c51,0xd80070451d800a6cbe,0x33b802df95c00515e9,0xa3d800fa8a3b800a1f,0x9497c10a7851dc88f0,0x668014750418a2f800,0xc00b82570014112750,0xe0058628ec0023a28e,0xe00702f4ee003ee28e,0xa7705ed02b85642f4a,0xee0017a58ee0970017,0x5ec389dc002f61bc,0]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 44 456 [0xdef18c0e51e8ff8d62,0x3c0e59e35bc9981ca0,0x83982bab839647c1cc,0x1ce0c0e686f26afe04,0xae0e8860740f039e18,0xbe]) (by decide+kernel)
def stopd6_29:=stops 40 [0x2505e9dc002f61ccee,0x17a1167708985e95c0,0xbd3b82f422cae00,0xbd3b8005eb83b88,0x640bd3b8005ee83b91,0x17a17277640bd2b80,0x5d400a3382f4c5cae0,0x705544b000d08a338,0x28e0a4a801c48292c0,0x800af873006028e601,0x570808a2b800808a3b,0x292a0084a28ee142ee,0x51d40060a3b804ab4,0x1001467005c28ea003,0x858525800d0a33a,0x9a451dc880041493,0x4770b88a2b840c515c,0x273001d514730022d1,0x66712a80146700146f,0x146f]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 65 466 [0x4526237952f2babe57,0x244c24a6f2b914c5f1,0xc4b36f1890aaf788de,0xff3bfef17de2575ba8,0xa7cc2d78c5b777c531,0x3c62d9f1ad68fa]) (by decide+kernel)
def stopd6_30:=stops 40 [0x2c284dd2c0085228ee,0x40310a3a8062147700,0xc0095c51dc0068c51d,0xee017051cc0030c51c,0xb11002c290e0033a28,0x3800a2bb3b000df8a3,0x9800a15733841400a3,0xe0029228ee0128f0a4,0x8a3b850b795c29228a,0x953b8f0678a3b80174,0x292a00a3e570678a0,0xb844c00af095101130,0x4760022f1476005212,0x473004351473002b31,0x46721b801467003111,0xb880014372951c2801,0x870029b2b800a4393,0x77100190521c4000ad,0x760014b1476001d314,0x3871477002c114]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 53 289 [0x3cc47c1cf3de07942,0x378d6079c303ca03a0,0xf40afe35bc7ff19df,0x83d203a42b83d27a3e,0x68ffc6f1bc607a8f2b,0x803d63be0e98ae0f50,0xf2b83aa03a603d603a,87]) (by decide+kernel)
def stopd6_31:=stops 40 [0x10014e10e005d628ee,0x14c51d8005380b9439,0x9bc51dc0050d89d801,0x1e1477220078524c00,0x1487677008752bb2,0xce0071228ee00a4657,0xee38b0028ce30b0028,0xae003f228eec828254,0x51d8002bc51d8004a4,0x521c0050dd9dc0021c,0x457000831477220190,0x3f628ee14e8ae0831,0x56e28ee003fa28ee0,0x8014770015a02e50e0,0x428275047801475047,0x290fcee010ee57001,0xb8628ec004b228ec0,0xc021e4ae0071a28ee0,0xc0110451cc00d9c51d,0xe3c51c]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 75 492 [0x85251f2549ef5af8c5,0x9dff78bc6358531f2f,0xf52ef91c947c9df04f,0x833e67e4c9949ec903,0xbf3d941974978127b2,0x7de35a5df8f94c95bd,0x994ab9a48ee4fe48ee,0x6399f799da77cee4ce,60]) (by decide+kernel)
def stopd6_32:=stops 40 [0xd9c8c28fc09b1550fc,0xf5271de1ec77386325,0x70fe378aa8a2ba1f46,0x25d8758a2f8c66d17,0x2c28f9181d628fa191,0x129085b8c0e114758c,0x7081c61477041c28f6,0xc772ef14574624f147,0x8ef8a21cbb8851de20,0xc66224af1292c4f8e4,0x6a62628ee31988b2bc,0xe88d1bc2d450b79dc1,0x97627a29e1dc44228a,0x39146f105c527c81b2,0xe14e0de129704f901,0xeb1a914f0ee44b145f,0x223c7f14f0224]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 50 377 [0x23ff195c1fb0d7ffe2,0xc01ac33078446681ab,0xe32bec0e39ec1e301f,0xf407984d1e6f260d69,0xad38c7c1e71507f807,0x728574c2003c0ff8,0xd880e411fa306c007b,0]) (by decide+kernel)
def stopd6_33:=stops 40 [0x57894c4895e25320bd,0x1f8382fc51f8253126,0xe8ee1c1a628ee1c2a4,0xf0494515d12a378e14,0x6f0ed245706d9b18a3,0x1b31055801b32ae25c,0x4020344ee5820344ee,0x44be8991fc3443c4bd,0xa1a25d86888397bb03,0x7d1363f86884497619,0xbe27c7f89d1fc65761,0x23891bcb8e3f9cac42,0x824952c082092585f,0x8391246854c916a416,0x4541091aa39648bd20,0x44002124942200c493,0x8ee01b091dc29248af,0x1c4]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 46 500 [0x2ccdcab8e3f6fe31f2,0xcf40c8404040241cc,0x32d5d396608047f908,0xfb8dff666f18cbb32f,0xb7c7873febefbe6f1,0x81097b70814081]) (by decide+kernel)
def stopd6_34:=stops 40 [0x23943ec916a10648af,0x24b05cc4123b83ec41,0x49482010490e088041,0x91dc88648af4410412,0xc2091dc88a48afd820,0xa39e48b52291048ee1,0x2f4414212354614917,0x1432f426c247e045c9,0x22e596a88212708a92,0xe5083891e8107123d4,0xf90cd0848f91630848,0x917a11734bd0848224,0x884915fb09183f094c,0xe100e3247d224922bc,0xf1cbec247e13bec247,0x3f093c0893ac712706,0x3b84ac7123f0304712,0x915e3893a3b8706992,0x494]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 48 517 [0xfd0825ee5ab43462b7,0xad1d7bb7daba2cff9f,0x93ae7f287dfbe2934e,0xd3535d4d35135d414c,0x34bdc1eccd225c59a6,0x14a64997b7]) (by decide+kernel)
def stopd6_35:=stops 40 [0xc2ac616297689a48af,0x40388ab20134479008,0x4478c2032ac806e14e,0xe10194f8880cab2033,0x518be30e649b8a117e,0x28c4064a963e10774,0x4c20321cb1308b9b6b,0x2080c93080c1fa772c,0x7004e92bd60c5976b0,0x31dc0161a33c02c507,0xb3f1dc2e2b0af00b2,0x59a10b3cb033ceb0,0x6d60834679e13d2bc8,0x3f4be8a51fc82031b3,0x83f4be0fd8a92be29c,0x97d1563f8bc87e95f1,0xab8bb1858e5d88687e,99]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 6 524 [0xf32f44e37f3]) (by decide+kernel)
def stopd6_36:=stops 40 [0xc9f8458e4fac34b8db,0xc1432ec816397668b1,0x31d78c5b081ac8c772,0xd20b04e4db20186b0d,0x512bc546317c2a2689,0x68a895e2a370b51791,0xa88cf97a2a221a5f45,0x9a25ee1cd96b15e3f8,0x2b8484d11eb9e3f91c,0x9086194f16237890c6,0xbc48573caf121b8538,0xe14e4f2688f1218b32,0x6a3f881c60f73b89e6,0xd0a311f2ec47df17b1,0x95e0054ca70023e90e,0xa3047cbb3ef1bc01f7,0xa9962d454eb16]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 11 118 [0xd3df2b962ad5dad6f,2]) (by decide+kernel)
def stopd6_37:=stops 40 [0x47c54cf32023e58d9,0x63e53ae888f8a99ae3,0xd115325c60a99662a6,0x5d331f29c54e2dc975,0x6e46dc5c8fe40c7cab,0x41c90a1cb0c5b851a,0xc028e477001cb2bc80,0xcaf01c8d19e006723a,0x3f723b802ea95e013a,0x76022ecaf018b91d60,0x17a578e59a27c60e59,0xb0b24be19c8d1b6397,0x6bae3fe6a4570a68ff,0xf657660892ac337315,0xf30d091e2eb988fcc2,0x982b4ae8bf1bf33029,0x198615799415d]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 20 525 [0x32b5f7576cbd8fd5db,0x19ebef2bf7996a289]) (by decide+kernel)
def stopd6_38:=stops 40 [0xcc688f85988fccb8ab,0x868cabcd88abcdf8ae,0x72bf35c29f30cb95d9,0x9855c8f105cc47e65d,0xc32ae30731579b615d,0x640a688f1840a55e68,0x3a5f5c20529f110295,0x30ae8c71be3146f987,0xeb18bb25daec8fe1db,0x5db2ed76c7f181c330,0x1e82b4eef420257e2,0x4e70e5a057fa3d40e7,0x9fa181c2112301e86c,0xb056b017d2d7d1a5c6,0xbec6495ac85f4b517d,0x3b360ad603b25a8]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 9 105 [0x279ab8995cbfbe]) (by decide+kernel)
def stopd6_39:=stops 40 [0x538ecc6595ac8764b5,0xb30932f63346f32160,0x1b30932e46cc45cbb1,0xc6cd4a431d6366989b,0x8fabbe22e4faeea626,0x7c688fe39a1a257c67,0xd17d520693e2221a25,0x44344cf5438344de40,0x5f29d4c4f94e8fea84,0x1a6f1c0a30933e4a74,0x8de5412620cf541261,0x4dd547024cdd541263,0x1508884999ea824c57,0xc2200c9a09f849863f,0x9181265e849d82b424,0x9d27d785f17a3024cb,0x21ce67aa1c1ce6f2a2,0x154bd38146f8f95422,0xf9]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 37 528 [0x37753f049bab2f55ab,0xabb5c0972bb4ad75ae,0xeacaacbd561f0fab07,0x56094fe294f]) (by decide+kernel)
def stopd6_40:=stops 40 [0x5eaf188b97639af8af,0xf8f53822ef8f95e57c,0xf8f55411af8de0822e,0x222f8af7c2ba5eaa08,0x67aa0f927d513d91e,0x71f1baa9f0e37953e1,0xa7c2ba6eaa08f8d554,0xd27b4c57aa1117c67a,0xa623caad313e646f8b,0xa67c20cf4cbce4793d,0xb8e267c6e991a67c6e,0xf84fdf063f09ed0063,0x15e11f200c9a469862,0x8038f8ed8d51bc9ed0,0xc20ed7c8041dc81637,0x2f826cbd391ae5e9c7,0xc7a9c7de0f92071f1f,0xe307]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 48 533 [0x19ac098c9dfa84caf3,0x3a8a7d5651b3546257,0x6ef8d59ad604c6ac81,0x178c092c4abccad3f2,0xacad9d]) (by decide+kernel)
def stopd6_41:=stops 40 [0x7c769c7df0f560f8b5,0xf582b4e3eb0769c0a5,0x8b57c40e5e8edbe2f5,0x48edf17a386f8bd64f,0xfb617d1b23f992be2f,0xc5d91ebe2f452df17a,0xec6d8fef8224bb0cd7,0x627428ce4cb911d7c5,0x8d7acbb4cbd24e9c9a,0x319f1ba989f5eb1ec2,0x419e0028d319e39a98,0x311e1469ad1b614698,0x6840c73a62ff23c735,0x771be37800a3b4758e,0x2d313f1c23f8518d29,0xa611736c02611733c6,0x1c4c22e6da2b]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 28 541 [0x9449bc2956429f16b6,0xb9a3f561fe3cf3d7c6,0x56666a933734]) (by decide+kernel)
def stopd6_42:=stops 40 [0x3a8a2989d089845cd7,0xbe24daf7a626d32f69,0x7cccf8e517e38c6f4c,0x8e71fd315693e2ca99,0xc739e4018f6547897,0x9533c214f0639cf44,0xea3f860890953ae226,0x19f1d22f84484a956b,0x8c9f5401319e222983,0x222988f541131aea8c,0xf5401006439322c91e,0x1bca84fc31bc81e18a,0x8aaa0880322ca84543,0xce1030ae9eaa82062c,0x7aa0038321c2221031,0x72a0c10c6f2a40f0c6,0xaa0838322ca8706748,0x2a0818575155429a4f]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 45 543 [0xcd5472f2e092b4bdb6,0x1ad97b42ccd5b2f5f2,0x929abec219485eef7b,0x3e5c1209b4a5d97ab6,0x7d95aa4b2b41948]) (by decide+kernel)
def stopd6_43:=stops 40 [0x1250c67aa111081907,0xea805431d5000863aa,0xc7540051cc75400f18,0x43021a6bee2faa0820,0x9708bee4baa08b8d35,0x818de4c23618de54c8,0x6a883a60db0c6f26d,0x9831bc9832fc9bc984,0x9530633d30a693f1d6,0x9f3034c4fa626127c2,0x898cf0098419c98944,0x67a633c026dc67808,0x9847433c02608b33c0,0x98978ed17c5ed313e,0x313e9ac11e14a988f6,0x89b18989b8ef17c2b5,0xa4989ea4989f4cb]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 23 536 [0xbf66ead2ec655a41f,0xfd959adf68cd60884b,0xb58dc31]) (by decide+kernel)
def stopd6_44:=stops 40 [0x788be27a989f649897,0xb0cd0018eb0ff4c4fc,0x1dc00ab4af0018224e,0x24c0045431dc0036c3,0x4c400200c870008803,0x200c17287003c8032,0x4af1010c578014d2bc,0xc53800818b24a0098,0x46c31dc00aacaf171,0xcf0678639c007c95e0,0xb2bc06c0c770018b2b,0xe0c738023f0c770045,0x61413ac23c0063af21,0x44063b8d3440639c00,0x9a20af088040649845,0x820324a15a2031dc2,0xd3c314e104062c92d6,0x3aff080c772fd882bc,0x188406]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 31 543 [0x88c8e5e30888977646,0x440446272e11096970,0x212f184484bc6de504,0xf7089808947bb3f411,0x89467a8c]) (by decide+kernel)
def stopd6_45:=stops 40 [0xe827e1031ec1f220af,0x44fce7c31ec27e1031,0x4f8c2862dc2060f13d,0x18f61150818f618b40,0x1ec4045431bc22a8ba,0x990c0880326430a103,0xb420880322c110065c,0x2f901d097c402200c8,0xe862f99200c7b2fea0,0x6f1e62f8c5a00c6f1c,0x34b70a52092bc827e1,0xa514d2bc537e16ec05,0x2dc20a696e29b60af0,0xc5b852840c738a6d4,0x201ac1d67062cbb45f,0x3852b00c7386b1e0eb,0xc770aa862bc37cb07,0x9184f60ed0c571c0ed,0x15a1]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 42 550 [0xaedf1f851217784246,0x2999a564e75882197f,0xd243246fac52432566,0x49b18128957c977a4b,0xf452]) (by decide+kernel)
def stopd6_46:=stops 40 [0x758c3f12ec9863d4af,0x68a02062c9a0c0e10c,0x38c0cb8f30818b05da,0x88c087e279870840c7,0x81c2103246302062c9,0x4c31a5c798634b8d71,0x7b040c59726218d2e3,0x6456106346b841a70c,0xbc20834e1916841031,0x497082d268d7082d25,0x818f4fc1031ea105a,0x81f25b8411b0c7b7e,0xea103e4b5081f218f5,0xb900818b22a102cc31,0x31ec1062cb7084a25,0x30839ea1850cb709b,0x961031ea108fc31ec1,0xc3342063cca44216e2,0x206d863d82060893c]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 90 530 [0x8b808422d0de9f92b,0x845e2b5d6976a4d77a,0x52e74ba55bf3673e75,0x22e35ecbf08c097eb9,0x8c8f570a087e5f846,0x5b6ad0856ea087c3e1,0x8c11a83ffd08cc08c0,0x80a087d0894b3bf5b2,0x3702360210858f64e5,0x223022e022d021602,0x3802320231022f0226,0x3915ea08e408470042,0x6b56e822715da56e82,0x93562959a56ab58474,0x55e]) (by decide+kernel)
def stopd6_47:=stops 40 [0x8821618ee11d0818f5,0xa5657e25ff2ed7fc7f,0x1f24f87ca9695e1f2,0x1fc62cb13e1918cbe2,0xf47f8fb1fe3e45f8f7,0x9d1ec0c7b13b862fa3,0x52f1fc330097d1fe3f,0x50c7b063a52fa4047f,0x8c2cb2ed4c47f0db46,0x414bb192065d8c1055,0xbf963b4007d94f8a,0xaf018841d603f083b8,0x415e002cc41dc2119c,0x7a43b023c0083ac674,0x7d63b00077d03b0007,0xfb3980077963b0007,0x1de74e73000ef]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 31 571 [0x426944ab9754c580a2,0xf8243fc4531fc4d992,0x8ac6f2a6f5abf51be6,49]) (by decide+kernel)
def stopd6_48:=stops 40 [0x8ce003041d4011a4ae,0xc420ea008d65700106,0xce883b805c107300,0x7806032bc23c0083a8,0x7900ab00810b0073a5,0x50b001c680ee00c0a5,0xcaf1d3404f90008020,0xe4111fd204d97a0181,0x83b8028dc770088a0e,0xc2cc02809d3b80042a,0x67c23c4ba221d2dcf0,0xb24a00d6e33c04434,0x20439cf042c7a80bc1,0x1071ec10a7821ce7a,0x610610b7001021cf50,0xe0020449d619a0021d,0x2dc008e843b4019395,0xf462d8f46]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 43 572 [0x92cedcc95fbd69bc6,0xaed45d65fd1e66f162,0xad261f7d37651aeb51,0x852ba5224b35d2912b,0xf7]) (by decide+kernel)
def stopd6_49:=stops 40 [0xc23c006b9d601824af,0x758060b2bc0061ce39,0x578048112758668048,0x90bb0023a90ed00a9e,0xc424d2bc965217a11e,0x9a42b5207195c7f63f,0xfa4d85f1048102758c,0x5e9ff8fe90717c7fa3,0xa21832dd0047f4810e,0x834ee1d40be227a057,0x7edc770089f8ee01f9,0x7c80ce93e02e6e39c0,0xbc8055802c85a219d2,0x478b1ae6d63f8029f2,0x8253a018fe782d4b74,0xc030795c7870caf004,0x8000e33a]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 31 345 [0x1057e8da44517f4e32,0x918fdfcc2441557e09,0x12009dbd1848a5a122,0x11e9e8fa1208]) (by decide+kernel)
def stopd6_50:=stops 40 [0x800719b69dc01844ae,0x479e0e32b88000e33a,0x23695c011b4af15b3c,0x795e80a3f9e6132bc0,0x780bc758046f2b8023,0x434c3cee00c2a5704,0x75806192b8030b95c0,0x57803c11275866803c,0x78716e11e78bb61b3c,0x132dcf05796a78716c,0x647a78af1a93c579e4,0xc21cbd2971fcf04495,0x95c01874ae4071fca5,0x8e257802cd29c030f,0x3b8031095c011c4ae0,0x29c0040f13b42c4028,0x9e257801cf]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 41 582 [0x269fad68c92092ccde,0xbdfd63d63f8fd60e3b,0x7bd1a253e7d6573a8f,0x453135182483b26f4d,12]) (by decide+kernel)
def stopd6_51:=stops 40 [0x6211e00cb0b1c878cf,0x77006232bc027995e1,0x57800ad40770017b40,0xc4075805080ee0030a,0xc027a95e0102e3ac00,0x48089804085804732b,0xc0188a039c0159a03b,0x74d019e400201b942,0xbdb129dc00e35019e0,0x2cf2ac5d401c32c00,0xc01c50770048136768,0xf2bc01c8c77080842b,0x20350af17138578045,0x25820290af0093e1ce,0xda00e24ec948039492,0x61d8e30030ab3c7281,0xce2efe0ab202ee5580,0x5814e202c0af00c3e1,64]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 45 192 [0x16f1fb847a15b965e3,0x6563cc0d502483c124,0x494581df2212501249,0xfcae06b01251984920,0xc998e3cedccde092cc,0x563cd58f3]) (by decide+kernel)
def stopd6_52:=stops 40 [0xc7003181c6c05dca7,0xaf00c059cc727100c,0xc03029fe0bb95e203f,0x1c6ff82ee53880fc29,0xe20228e579e1012be4,0xde20321657880c8495,0x1044af0121a538808,0x56a309dc0120569da,0xac4e77000ad90f3b80,0xb40ec00902b4ec0015,0x8a4ae0015ba0ee0015,0x801968eb00a2d1dc01,0xac048895e0251eb491,0x1d4006283b80137da3,0x85c750050b8ee00314,0x8401419d080283b802,0x4b00283467005068ee,0x2809d92600a0216]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 42 587 [0xb1e79a76c66b676ec6,0xe2aeb5eb7b32f16a9a,0xfc409204fbc5f10a6d,0x12c9249a6d]) (by decide+kernel)
def stopd6_53:=stops 40 [0x25c0283b9100501126,0xc00c7541dc014163b8,0xcc5a0141dc0143159d,0xc0033d41dc0143179d,0xc0032541dc0140459d,0x770051e0ee200141d,0xa39cc00f283980287,0xa02e4ee019141dc014,0x302ecea00302ecee00,0x2ecee00b82ecea00,0x682ecce84002ecce84,0x176930008582ed2c00,0xd19e0062e3ad10008,0xa842bc00c09d923003,0x60061a3ae100186589,0xac00c0859290030d19,0xf440060448c609a843,0xd46f0033b1c6003aca,0x6163ac00c0eb3ac4,0]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 86 594 [0x25635b709540950b72,0x5835095cf6b6f69f78,0xc12d812d012c8aedc2,0x3de0978f04ba04b87b,0xcb7097809708ff825e,0xc478261167a0980097,0x13111acd4a9f04c604,0xc8c26133596825b112,0x988b04c804c847e098,0xe8698c25c1f4a09940,0xc541329184c22c7412,0x884d004ce04c804cc2,0x4d27a1e73e595eab3,0x71ceafa5]) (by decide+kernel)
def stopd6_54:=stops 40 [0xc38c623a956304d4ab,0x9719e0060a39c600f0,0x1a5c75c200b8cb006,0x800859725200d2e32c,0xbc0489956880045c91,0xe74400784e70cf1e12,0xc86c20068cf4400874,0x63c20013b20f080042,0xa41e10014731e1003c,0x33c00435d907440021,0x29c01a08b33c00679a,0xf043b007e0876802d1,0x816676a20010b20e03,0x10b24a400042c86800,0x50873882800863803c,0xf0873802e908738035,0x1432bc004d8771e0c,0xd008ee57800820e768,0x110008e1070029610e]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 83 217 [0xde8ed9982693307882,0x26a07ffddff6ce3cc,0x601e804a001e67826a,0xff9e66f04d804d404d,0x979ff09b803e409b4a,0x5a3f46dfe309780944,0x4d404c804de2ff84a4,0xb84c401fc04a604e00,0xff184e24bcbdad2fac,0x608919822202200bfe,0x1db39822a04b004e44,0x95c045417e089812c,0x13fc273011623]) (by decide+kernel)
def stopd6_55:=stops 40 [0x3980041c73e43c10e7,0x220e0020439ca0020e,0x853800830873a20190,0x504eb08f0010eb0830,0x96421da02454af0010,0x75318ee007a31ce00,0x11822cee0118eacee0,0xe2e211657803d18e60,0x8e2e2122538b8c8b95,0xcaf01f8c1d820a02a1,0x2464af01b0c1dc0094,0x291ac9dc008b691dc0,0x16f63ac8b433d21d60,0x7d690e70cf24d2bc01,0x8738091d2be46c6f00,0x290af007f657800c34,0x136a43b4027f95e29,0x7104837275917a42b4,0x24d87]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 77 279 [0xf020429e5d84ea7a32,0xcc6a2fc82770276025,0x4de04dc04da04d604,0x99c09500484f004e6,0x4aa104f204f010bf,0x840a03c8140cd5c84c,0xfe13802fc26c02681d,0xc09e48c27a33209649,0x9788bf09d42096809e,0xecae08f96b4bdad2fe,0x3a23e09c81ff812815,0xef84882aad5c13b01]) (by decide+kernel)
def stopd6_56:=stops 40 [0xf2bc74d215e00ff4af,0xb48578014b48768091,0xd007fe57804838ee2e,0x95e10690af009021ce,0x413ac23c0243ac0200,0x9e23c012ca43b40241,0x189b9ce72a19e5792a,0x30673805c72bc006,0x70a4d02be51ea073a2,0x81dc88f5039c06ca07,0xf05c99e10740af003a,0xf3199dc018c7f1dc03,0xf0459dc0033ff1dc03,0x16995e03f05c99c03,0x25c06232c0622d33ac,0x78047923c0620b932c,0xf419e4ae78af012425,0x3195c0320cb99c0095,2]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 44 316 [0x7c1400826d014023e5,0x28602b202844b82824,0x3ca272e6b02884768,0x30520f04fa04f8028a,0x9f8052cf4b829247f,0xa7013e91f09f809f0,0x2d1e7ef5bc]) (by decide+kernel)
def stopd6_57:=stops 40 [0x618459ce2260030ce7,0x805c31c8000c331c00,0xce99e02e0459ce8,0xc049195e8800ce99e4,0xc01b595e4044c01642,0x9a017d4af4400f1641,0x5c00b0dd99e002bcb1,0xd2bc01e0b539c031a9,0x100caf0075a57003a,0xe292a0a578a4a8195e,0xf657806372b8028395,0xc049294e011ecae008,0x9d619e362579e6392b,0xb0cf3772bc9bcf067,0xec0124e579011301a1,0xa4001179d200df48bc,0x7804332b33b0f11795,0x3619e018ecae3853c4,0x1b11f4ee019]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 37 639 [0xe97e4a609b4b9ac092,0xcd1ea8fa3f5e8dbd2f,0x1b325eade47291da97,0x33f5bc6b595f]) (by decide+kernel)
def stopd6_58:=stops 40 [0xdc009dcae004efb0ee,0xdc00e5f61dc0360f39,0xdc00e8f61dc03623f9,0x525780c9b0ce007b61,0xc020295e00ca4ae006,0xe2bc8643c67809292b,0x56e679000272678e99,0x5aa53801d3d0679000,0xbc031e95c024acaf00,0x8fcae0125a579c39e2,0x801ce0ce0039c19e01,0xe70837047800877066,0xcf007a4bcee44006c4,0xc73003c38e7641c878,0x1339c01e0af39401e1,0xf1d68b21e31c01e4,0xcf15e00f0a09d611e,0x12a282559e1412ad9]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 56 640 [0x128ed58131943d4ae5,0x3fc95a46abd31da3cc,0xd632d55c6f77b91295,0x4768a251f8992292f9,0x60914fa5c92698c97a,0xc9671e496a472a31fc,0x94a46ea38]) (by decide+kernel)
def stopd6_59:=stops 40 [0xe33c032395e01914ae,0x471dc00705f9dc0320,0x7483b8006095c0030,0x190719c004ac71dc0,0x72ac012195c0090caf,0xbcec0048615e76802d,0xa40057b249d80090c2,0x15ec9674802d70af3,0x800a5caf01902bccd0,0x43c83b00043b269d,0x8f0065802970873b4,0x41a8795e106a1a57a2,0x99e00ebcae0075e578,0xe57004072bc009c85c,0x89d611e024c4ea00c9,0x5847806513a823c032,0x1e024cceb08f00a227,0xd10f5843d4049a94e1,0xb0be1eb1c5f224152d,0x4fb]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 76 648 [0xb903ddf259978d1246,0x72598c8967df2ee1d2,0x7f9dbd667fe67ec929,0x7f7a38edef33fb33f6,0x68124ba55b923b4a99,0x7e5ca6492a98c96a47,0x591ba2198fcbc68e54,0x38d1aa2ce2aa8fc8d5,0x48a5324ca]) (by decide+kernel)
def stopd6_60:=stops 40 [0x42c7ac9b8fe4fa38be,0xdc232997aa6e3f8de8,0xc5a841c1327b1ae842,0x87d9661f658b50fba,0x7db2b92ecaa1f64b95,0xed96441561662fe5e8,0x57e210cba75e265b2,0x75841ca61a20af3091,0xa8441561f620b1ca1f,0xfb106395087d8838c,0x441561f62195cc7655,0xbf883b7f0bf883b64e,0x30a20af1cf10538598,0x14ec0b64a7188041d6,0x5b255ca2d92acb67e,0x938b010638c6020e32,0xd19f27637b0102ce63,0x1810bcceb1820]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 34 657 [0xbbf7c928dd4b824bdf,0x37cbef73d5db04fa5e,0xdf56637cc09149adab,0x29028c6d4]) (by decide+kernel)
def stopd6_61:=stops 40 [0x32c6083475c21820cb,0x918c0820b2523041a,0x1d657b2f8de886041,0x3ac632f95630bccab1,0x7196304163ac6080eb,0xd129d1041069071069,0x1041641ff041076882,0x41c20e70816620ed44,0xc20808739420e10730,0x75e265b1075882d32b,0x7584be21065e2105a6,0x20c7108f247e248110,0xd1057857882c66a2b8,0x38405f9dc65220af3a,0xe1c2241dc1823841dc,0x15648620af12b1c20e,0x74921857883b4b5c4,0xf97675e20af2d70af1,0x609]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 58 662 [0x1495b90a852604913f,0xe3495a6b66b66ccc62,0xd4aef524e922a77d33,0x93ff795fe7b9a49289,0x6ddee92503ca3e297b,0x2bc9ffbcaf27fef10a,15]) (by decide+kernel)
def stopd6_62:=stops 40 [0x4427e10d54427e10d7,0x213f39f35e4f44fcbb,0x174882dc21a727e3da,0x2dcb30b70c72e82de9,0x8ae9411ec2dc7134c8,0xb9431bc43d814e21f4,0xb12ac43d715621e30a,0x923dca38df28a378c3,0x6f0408d1c6b4a58f72,0x18211a38de08d1c17e,0x344ac71bc11a3a41bc,0x8e74670468e0d33382,0xb11868db501e25e846,0xa3020789f23120cbb0,0x2d5913f96a10d0789b,0x454bb1cf344bb20f1,0x3c7f94d1fc233097a3,37]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 54 670 [0x248c41714a617947e1,0x4dbcc45d4dcc6f99bb,0x3aebcd0934ca49ccf9,0x9148bbdcce931125d,0xe4ee2ccbaa63312592,0x747]) (by decide+kernel)
def stopd6_63:=stops 40 [0xc82009b3685cc38cbb,0x30a5dca88fe4105832,0x7e10c293e30ab8bb18,0x22397d2a63f901852,0xa193e8e610b79551fd,0xe20cca4f9066327d00,0x74018ef0ee208031cd,0x9d916ecce3f906480d,0x40ce42d9203a13d99,0x8bd93e4038d01b6410,0x659ff0b36059e59cab,0xa57a42fc2dcb3ec15,0xd9fc2bcecd814e14a9,0xd86d4774be3b3f8539,0xc2aa3ba570da8eefc3,0xec36a1365f0768ee95,0xe15509b2b86d426fe1,0x3b426ca]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 15 551 [0x34bf6c11e912d76bb3,0xaab4e3]) (by decide+kernel)
def stopd6_64:=stops 40 [0xe66b1772bd9a4824af,0x9b1773b43b426c5dce,0x2f99b47f501365f240,0xac8fe2f213657c609b,0x5c295415e33e1365ec,0x9ab0478529a23d81a2,0x75900960eb382865d,0x54215e13e5839c258f,0x5b2fa3582bd8462dc5,0x33918ee8ccda5f469,0xb6cb68d60ae6118b61,0x78bcb029cb6ec15cc0,0xa72018670d30eda85,0xee5829c296e14e1876,0x8d361dac1c640b5832,0x4ab602cfd8d327161d,0x419bec196403b]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 55 683 [0x6f2d6518fa3e04913f,0x6cdaba14b8dedfac13,0xf15b5f4ade77c64fc5,0xcdc12604958c9924c6,0xd64fe590f59eaed7a]) (by decide+kernel)
def stopd6_65:=stops 40 [0xc970edf05590d160cb,0x7b0478528b391ec059,0x9c555815ec06d4b716,0xa5602ce63852b02093,0xe2aac0a7602cf60c70,0x60538c16726d807694,0xd84b096ac257c9795d,0x9cd3612ca4bcb1b029,0xd6c15f2cec09718c05,0x8dafcb073876fc2bc6,0x48de1dbf0a7155f853,0xc5565acaf1554857cb,0xfc2b4434be96d0ad2b,0x9711fc2b44e4be96f1,0xb2f860d2976a0694be,0x70a82bc628ec79a80e,0xc0e150758c501d67d0,0]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 35 555 [0x6563cd5eb77a7328ed,0xb21585646aed5c4fcd,0xa3685661bfa42b3082,0x56878256024d3de3fa,0]) (by decide+kernel)
def stopd6_66:=stops 40 [0xf2a074571f4a0744be,0xb1baa069cbe505971,0x66cbe84a069cde84a,0x5033668de44a0d1aea,0xb28081667e2835d8d7,0x8f6973085ba8083127,0x873a80810e7aa8083,0x2ccbe502365f0b1a8,0x5f09ea82f99c5415ea,0x2998fea041cbd501fe,0x497619aa0bb1a9505f,0x572ea3fa80db2f9404,0x44a47912ae2ac89461,0x44a10b1da44a688f84,0x3c62439568889421ce,0xd95e1d61765f2439a2,0xcf9181d61767d07085,0x18582e]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 29 592 [0x15b0fcd1056a6beca5,0x92d90960095c0958f6,0x7e35a15b91fbf8f32b,0x25c1f4a2a6bc15c09e,0]) (by decide+kernel)
def stopd6_67:=stops 40 [0xd385d97c303842eceb,0x34e1766f422c1766e8,0x3c216e102cc2ecfc84,0x840bb39c20e0bb3d8a,0x61d6689f0eb5c5d8b1,0x2ac62e13b3ac60e897,0x21a36c61aec69ae13b,0x99a13b23c384d11e32,0x18c08312798828c086,0xd8c3b52ec604ec2769,0xceb181041cf9182865,0xaf08277e0eb20104e,0xcd1b6ce23021d62d61,0x8616630384c1d6303a,0xa34c65c2cc60cd976c,0xcd1b630d04e9b68861,0x1268db1970d1a63066,0xe1346d8c6068d3189,0xc0e134658c]
set_option maxHeartbeats 0 in
theorem stopl6_67:stopL6 stopd6_67:=stopg6 (stoph 69 428 [0x7c25e230f87c2b90b3,0xd1ef50adcf612f9ef8,0x8d66b7ef05762a3415,0xf4dcc15e16f958a098,0x6f0af4d66eeb6af36f,0x12b06f6fd615e86e6f,0x52a1b857866ab215c0,0x775852c04c86b773f0,0x57c1bfb5d7aeb0aa8,0xf052a]) (by decide+kernel)
def stopd6_68:=stops 40 [0x18102ccf918684eccb,0x9c460434ef0c085931,0x63021d63038580448c,0x6753ad9cc209d9d62d,0x8758c092ee7d0413b,0xee798c97b0875cbc8c,0x20e3c86041c798c08c,0x63021c63020439e230,0xd846792ee5f421762c,0xcaf1823a10f91864e5,0x5c9b0eb4752bc3acbc,0xab67b1bc56c6136305,0x98326c64c09572fe30,0xd1d4eb181d65e6758c,0x113b2ac6059976303a,0xad9f461362d630ab0e,0xbb67d18276658c67b2,0x1d1344fb3c8f6319dc,0x286689f]
set_option maxHeartbeats 0 in
theorem stopl6_68:stopL6 stopd6_68:=stopg6 (stoph 77 703 [0xe99369b79bbade46e6,0xff37b7eb249b8a634e,0xce7df4eab5b69cd5bf,0x653da2d6de45f7d466,0x6534527956fb7d5e6e,0x778df37f3b66e6f6fb,0xdf366e37f3d7c4fec6,0xfb59b332294aa8ede4,0x476ddacc4fcc6f]) (by decide+kernel)
def stopd6_69:=stops 40 [0xddc34b8d748b34b8db,0x8b319b5c5d8e89a5c6,0x19a5c6da234b8d3b8b,0xe1a5c698cd9a5c6d8a,0x41072e3cc2059ae3e6,0xb70810eb8f1083971e,0x4bcd1af09912e4a610,0x39a27c4bd224d19e88,0x4bef042c92b2344b99,0xa25e1071ecc82163d4,0xfc467f2bc4bc20439e,0x599bb0866c9f1a7344,0x839bb0820c49af0820,0x1c68d60838d1ae10d0,0x1843463843410e6a84,0x84346b88e84346e8b,0x831268d7681084bb4,0xa27ced4d13e91a689f,0x9e9]
set_option maxHeartbeats 0 in
theorem stopl6_69:stopL6 stopd6_69:=stopg6 (stoph 47 392 [0xf2858c058a04d45be5,0x8e7bf6f0b14d426b3d,0x24b7ede1631a859005,0xf3df0638b4df7ff30b,0xb78423302c50299026,0x2cd02cc02cb3df0b28,0x26156dbc36fdbc2c60,0x137a3ffb7859c]) (by decide+kernel)
def stopd6_70:=stops 40 [0xb344b87f9a27e6145f,0x872d12dd44cb44b732,0x7f48f085bb40838f69,0xf043d7f044913d5a0c,0xb5821eb7bf043d4287,0xb33b73d450cb13e1c,0x81667a90081666e84,0x828658dd685085ade,0xbe1ca10b1ea53e10b5,0x11454b708d0e4bb438,0xfcc68ff3162fcc48fe,0x97b3223fa9a8ff31e3,0xe11a2cbd9931fc2344,0x6a841ce0d60839c1a,0x7a841c17e7a840877,0x3a39c20e0d339c20e9,0x51e1071ec107]
set_option maxHeartbeats 0 in
theorem stopl6_70:stopL6 stopd6_70:=stopg6 (stoph 65 719 [0xd609f13bfb59df87c6,0xe92392429304ebd641,0x7551bd9343d3ba04da,0xe97bb7916df77264d2,0x77e49871ebf2eb37b3,0x4fa9314bb5f9759bd9,0x8cca4f695825764cda,0x6a5ef125ef9]) (by decide+kernel)
def stopd6_71:=stops 40 [0x8382fcf408394ecf6,0xa041d20f60c10838f6,0x3d820e0d339820e907,0xd1cc1073a3d8a8c20e,0x494214e10bd4b50839,0xa58f669610bb9951fc,0x8d1a5eccc8ff32e3f9,0x8c73b48c62bda3c7f0,0xccf10336f8c678819e,0x62de306397c20719a4,0x18c570819d4c63b994,0x4cd9dc20718eacee69,0xc633840cf4639840e3,0xbe1038cd26670819b7,0x9462da334197d1a674,0x3de0c7a873b22db2d9,0xc7e493a85bb40e5a87,0x521192fa67]
set_option maxHeartbeats 0 in
theorem stopl6_71:stopL6 stopd6_71:=stopg6 (stoph 102 728 [0x739fca1f7ef97bfafb,0x97be5ef851e5eca52d,0xe5265f648a5093bf47,0xcbdca26d2ec964ce4e,0x90fbe4ecbdf3498ca3,0x4f27d24724f242fca6,0x6c9cca1ca7c9953897,0x4297659e73fa6cb4c9,0x917f6d2e4dfa53e935,0x2092d76ca6ab66ee37,0x9704cbf8a5fde97b7a,0x136cb5f795fe]) (by decide+kernel)
def stopd6_72:=stops 40 [0x2325ecd08fe233b0be,0x38df34a3dcd18fe2da,0xb2f9a3e917d3522fcd,0xfe6bc7fc535a5dd29a,0xf994982f66cc7f9b11,0x225b2be906395d36a3,0x5c2de905997c4b637d,0xb735ba45db4ad227e9,0xd9dcd292a49dd49a5c,0x95239a912d95cd2912,0x6de917cd290849ccd1,0xa44f52b85b529b92fa,0xa934b96c6b748ba695,0x24a76465a53dc3b92d,0xcb496caf9bb1bccb44,0x10b0c72b8]
set_option maxHeartbeats 0 in
theorem stopl6_72:stopL6 stopd6_72:=stopg6 (stoph 25 344 [0xa2bed695ac9fb5ec2f,0xf05dc05da6b85dc05d,0xf7ac17796826d6]) (by decide+kernel)
def stopd6_73:=stops 40 [0xb031cbe9bf1fe6f47f,0xe1ca18e570b686397b,0xc31cbd1c18e5f34c8f,0x6bb29c12dd9622cc2b,0x627da6d91635d1322c,0xfd905a96f3863fa479,0xac85b4b565b0b79c51,0x2dc83249535d908396,0x2ec8bb64d3a53b29c7,0xe2d990e2dd91dd96c9,0x36410e5ab20af2d590,0xcb2cd94e496a92ec8b,0xeca73c979cd644bb29,0xaa5b4e9b22cd94e896,0x5934f96cc9a7cb7653,0xd423fb29d72d]
set_option maxHeartbeats 0 in
theorem stopl6_73:stopL6 stopd6_73:=stopg6 (stoph 33 748 [0xf7d1fa2f7346e237b3,0x9c7ed63d63367ece31,0x68f58f58e3]) (by decide+kernel)
def stopd6_74:=stops 40 [0x32bda84717c39a64be,0x85a97c50221657446a,0x58409d627a21657085,0x32152578858e2f8808,0xb1c513d2bd266215e9,0x97d3b238be201c738e,0xe27bf8be9dd1fc74ed,0xcbf8befc1fe5f4ef8f,0x88abc41c65dcf08fe1,0xe29e72ef14f29573c7,0x58ff8a7a4bb0e5c45d,0xd4e47f201561666dcf,0xfcb7b93de53cf6dc29,0xe5329365ecf88ff703,0x5e5322de57989a4d95,0x95e72277a5e85acf99,0x722626579de8b7]
set_option maxHeartbeats 0 in
theorem stopl6_74:stopL6 stopd6_74:=stopg6 (stoph 26 719 [0x30c79bde318cc68c2e,0x2f12d27e17805ef17a,0x1788178064b68]) (by decide+kernel)
def stopd6_75:=stops 40 [0xe0b516f39e7d42d4af,0x8b799f3ee16a2de679,0xc95e442a2e57aa085a,0x4ef0af6a57857910cf,0x79fb24125c6120966d,0xdb4db9ff1dc9067f49,0x523bb5487f96e4038c,0x16e4ee8fa5ed008eed,0xa6d23beca032bcda76,0x4b3a05d85b9cb8f397,0xfa071dcb54d12e30b5,0x6f0e0bf706f0e70e8c,0x8378748706f0608e70,0x4a95e39c3a3384ac73,0x90f95c20643e579878,0xad5af0af6ab7857881,0x5e1a617e5786085f97,0xe2f72bc305d1]
set_option maxHeartbeats 0 in
theorem stopl6_75:stopL6 stopd6_75:=stopg6 (stoph 42 754 [0xa4995959a6a7526092,0xcb8daf304f3c9d15ef,0x8d1e4956a0c6a25122,0x7649ffa56459048a63,0x6571f54689166]) (by decide+kernel)
def stopd6_76:=stops 40 [0x6995f21d15e25720bd,0xe1ce8e72fb1c578958,0x7e05fc82fb20e74679,0x412382fcfa12b1c17e,0x8e0bf37950c705f9f5,0x2fcbe0c11c17e7e17c,0x74770e0d30bf3b8304,0x565f0608e907e0e0bf,0x12f830470699dc1822,0xe8be0c11ce8ee2a30c,0x4a0e3d8305d15c182,0xc5ee77060aa28e3b83,0xc3a41ec38bdcae0c11,0x2b1d20fc0d91d20de6,0xc3834e41dc25720be1,0xd17c3a43a3b8a8e417,0x4ac70699dd21d15d21,0xd8958e3b84ac73a3b8,0x5741638ee2fb1c5717,2]
set_option maxHeartbeats 0 in
theorem stopl6_76:stopL6 stopd6_76:=stopg6 (stoph 115 758 [0xdcf268e76490e4f5a2,0xdf277bfaddef91b9e4,0x5ee4fc948a2f7c13af,0x49a2439978edd1669e,0x54ef9a4a3ea55147c9,0x251974db93be51f2a9,0x1f14c71f2aa3409219,0x693ffbf559347efc13,0x4fa494e496aa0fb25a,0xa72ab36ef75aebdf2e,0x9f2a33efe4cbad556e,0x592e98f92c97bcadca,0xf90ce5cfa4ce55658e,0x8fdf346892392398]) (by decide+kernel)
def stopd6_77:=stops 21 [0xe2f8729e97d41a38be,0x11ce8ee4191c5f1b88,0xe1ce8e64191ce8ee37,0xda0f0af2b720e74671,0xada130872b42be844b,0xcaf1255192be85421c,0xf686c77a191dc49685,0x2f56c436cb729344f2,0xe8ee59a68973633a5,5]
set_option maxHeartbeats 0 in
theorem stopl6_77:stopL6 stopd6_77:=stopg6 (stoph 38 656 [0x91fbfefe5e42e50bdf,0x1847c31023e1858187,0x3022d31861e05d006,0xd32f1862205d01830d,0x7831202e9030e03032,0x4c3140313133a293f,0xc5]) (by decide+kernel)
def stop_d_6:=((((((stopd6_0 ++ stopd6_1) ++ (stopd6_2 ++ stopd6_3)) ++ ((stopd6_4 ++ stopd6_5) ++ (stopd6_6 ++ (stopd6_7 ++ stopd6_8)))) ++ (((stopd6_9 ++ stopd6_10) ++ (stopd6_11 ++ (stopd6_12 ++ stopd6_13))) ++ ((stopd6_14 ++ stopd6_15) ++ (stopd6_16 ++ (stopd6_17 ++ stopd6_18))))) ++ ((((stopd6_19 ++ stopd6_20) ++ (stopd6_21 ++ (stopd6_22 ++ stopd6_23))) ++ ((stopd6_24 ++ stopd6_25) ++ (stopd6_26 ++ (stopd6_27 ++ stopd6_28)))) ++ (((stopd6_29 ++ stopd6_30) ++ (stopd6_31 ++ (stopd6_32 ++ stopd6_33))) ++ ((stopd6_34 ++ stopd6_35) ++ (stopd6_36 ++ (stopd6_37 ++ stopd6_38)))))) ++ (((((stopd6_39 ++ stopd6_40) ++ (stopd6_41 ++ stopd6_42)) ++ ((stopd6_43 ++ stopd6_44) ++ (stopd6_45 ++ (stopd6_46 ++ stopd6_47)))) ++ (((stopd6_48 ++ stopd6_49) ++ (stopd6_50 ++ (stopd6_51 ++ stopd6_52))) ++ ((stopd6_53 ++ stopd6_54) ++ (stopd6_55 ++ (stopd6_56 ++ stopd6_57))))) ++ ((((stopd6_58 ++ stopd6_59) ++ (stopd6_60 ++ (stopd6_61 ++ stopd6_62))) ++ ((stopd6_63 ++ stopd6_64) ++ (stopd6_65 ++ (stopd6_66 ++ stopd6_67)))) ++ (((stopd6_68 ++ stopd6_69) ++ (stopd6_70 ++ (stopd6_71 ++ stopd6_72))) ++ ((stopd6_73 ++ stopd6_74) ++ (stopd6_75 ++ (stopd6_76 ++ stopd6_77)))))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 stopl6_1) (LevelN_append stopl6_2 stopl6_3)) (LevelN_append (LevelN_append stopl6_4 stopl6_5) (LevelN_append stopl6_6 (LevelN_append stopl6_7 stopl6_8)))) (LevelN_append (LevelN_append (LevelN_append stopl6_9 stopl6_10) (LevelN_append stopl6_11 (LevelN_append stopl6_12 stopl6_13))) (LevelN_append (LevelN_append stopl6_14 stopl6_15) (LevelN_append stopl6_16 (LevelN_append stopl6_17 stopl6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_19 stopl6_20) (LevelN_append stopl6_21 (LevelN_append stopl6_22 stopl6_23))) (LevelN_append (LevelN_append stopl6_24 stopl6_25) (LevelN_append stopl6_26 (LevelN_append stopl6_27 stopl6_28)))) (LevelN_append (LevelN_append (LevelN_append stopl6_29 stopl6_30) (LevelN_append stopl6_31 (LevelN_append stopl6_32 stopl6_33))) (LevelN_append (LevelN_append stopl6_34 stopl6_35) (LevelN_append stopl6_36 (LevelN_append stopl6_37 stopl6_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_39 stopl6_40) (LevelN_append stopl6_41 stopl6_42)) (LevelN_append (LevelN_append stopl6_43 stopl6_44) (LevelN_append stopl6_45 (LevelN_append stopl6_46 stopl6_47)))) (LevelN_append (LevelN_append (LevelN_append stopl6_48 stopl6_49) (LevelN_append stopl6_50 (LevelN_append stopl6_51 stopl6_52))) (LevelN_append (LevelN_append stopl6_53 stopl6_54) (LevelN_append stopl6_55 (LevelN_append stopl6_56 stopl6_57))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_58 stopl6_59) (LevelN_append stopl6_60 (LevelN_append stopl6_61 stopl6_62))) (LevelN_append (LevelN_append stopl6_63 stopl6_64) (LevelN_append stopl6_65 (LevelN_append stopl6_66 stopl6_67)))) (LevelN_append (LevelN_append (LevelN_append stopl6_68 stopl6_69) (LevelN_append stopl6_70 (LevelN_append stopl6_71 stopl6_72))) (LevelN_append (LevelN_append stopl6_73 stopl6_74) (LevelN_append stopl6_75 (LevelN_append stopl6_76 stopl6_77)))))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:3101=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 105 105 3101 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=3101) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x57f62ec9182f46547f,0x65fd1087997f43e3fb,0xe65fd1287997f4461e,0xc0f32fc107997d44e1,0xfc25c3ccbf0f3b45f9,0x7b8bf881e65f879962,0x201e65f86487997e1e,0x32fc3cdc17e1e7e0bf,0x22f83cc274bf0850f,0x857f02c5ff00a92bf8,0x257f0bc57f0dc57f08,0x2bf8682fc84c7fe026,0xe008aee013a57f0085,0x32cafe168afe070af,0x62bc25f815fc0c15fc,0x700a12bf81]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 138 105 [0x75dfab959055b9caab,0xac9dfab9d276c5eab2,0x73f3743abbddeed5de,0xce94b1ba46eef2ea17,0xd379461fd5d595ad2c,0x56356afafa9fdc3fd9,0xab8827376beabd8c1,0xf1ba2f9a4b192bc4a3,0xb1155f17d27434f50f,0xefa87f56250fe5ae65,0x907f0ffac769555d8b,0x2fb946ac9d54a25a]) (by decide+kernel)
def stopd7_1:=stops 40 [0x29cafe1d8afe128af,0x57f054b2bf82a895fc,0xfe1e0af21c0afe0192,0x51495fc084cafe0e0a,0x257a2e057f00d52bf8,0xfc154cafe1a0afe012,0x2c579b9982bf82a695,0x7e12e8fc08974be373,0x3f81400c53f814030,0x500fe200a01fd2814,0xb7947201f6aaa3fa2,0x5e14b00af81f0b7610,0xe540b47daab8ff02c1,0xb7a2d1fe8ac7f49d1f,0x5178ff00424b76500]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 177 126 [0x2340fe2dd0218cd9f2,0xc3feb1e7efdc3fc710,0x6f2fb87fb3a6f02388,0x745aa0479993ca30fe,0xfce3d43f87fd409023,0x635604702f3d7dfb87,0xc95e668d5cec602445,0x90ee81145be0491183,0xf7ce3f6204a0aea049,0x4b804b11ea048004a9,0x5f2d43fc6e8be04880,0x4d1eda04c8ed80980,0x9681384bf409b15f26,0x2644fc5f2e937a04e,0x3751204f004d8c92d9,0x290274027c24813879,0x10ac7c981425be0500,0x377ab6c8dae6051005,0x980a3226f8c64b354b,0xaa6b1014801482aaea,0x3b6562656dc4deaae]) (by decide+kernel)
def stopd7_2:=stops 40 [0x18700b7a331fe8c47f,0xd47f4500b1bf72016e,0x9f105804f8dfc02f68,0x1ab80579ba8ff0055c,0x4723fd1b8ff008ccaf,0xf2015700fb8901e1df,0x93805e871c02f95647,0x3ec56e013e323009f1,0x956c7fa3b1fc840081,0x1e8fe4206837e06c2f,0x3fa280e0df14b805ed,0xbfa411fc706017b47e,0x3c3bc7d6017f007cc,0xfe3f300bfa431fc216,0x8010e5ec01c5f1528]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 181 117 [0x21c277abaf763afab1,0x5faaa04c00440aedf0,0xaf81161b599d0228d7,0x9a0528e771e0460617,0x78fe04f0cfbad02988,0xd71a3e4c20538ef57d,0x4ca9be79abc730ab84,0xc4cac4c05491301500,0xf302a402a0562617af,0xe6f4fef147d79eafcf,0x815413f5f8a3eae775,0x56011e66c976bc9f2f,0x459bab815401201b81,0xafafaae056805611aa,0x73dde704d33bc60ba2,0x67062af602b88fdcf7,0x63c0b01de0fcc0af1c,0x28007da0591102c47,0xb301e8f02b0d7edf,0xfc7763c0b600b500b4,0x815a7bfafa3812446e,0x540932377]) (by decide+kernel)
def stopd7_3:=stops 40 [0x52bc58e015f006ecbf,0xfd5747f1fb805fc023,0x336017748a3f8fec02,0x597d48e3fc00892ec,0x17b4923fc03bf2fe01,0x2247f0fbc02fc4760,0xe042091dc001123bbd,0x183f0b74117c08654b,0x891fc0890629fc089,0x9102247f100448fe94,0x8ee00b011fcb01063f,0x83f4bd0448a5e80580,0x8fb58d8bf580821fa0,0x2608bf045065f90580,0x3f8232f2f4108f97a2,0x83723f811e097e15a,0]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 135 183 [0x7af93bd5f5edf87eee,0xbbdafe3b8d1f2bdcca,0x8d5c39bb136c5deefb,0xdee638b97d9ce3645f,0x5f9eeb636319d6ca55,0x7ba1e53d7c5f47d75d,0x6676caabd3b06afdde,0x3be4dd87474fcebbea,0xa45f1265f7c995bee9,0x44a6e9d7df7db6b729,0xeb2acf74812e34b255,0x8bdeddcfaa96a4993b,0x2f4d3ef5b3]) (by decide+kernel)
def stopd7_4:=stops 40 [0x2ec104e47e8005c8ee,0x802e47db6e45ff212d,0x45f020c5f0255f2f8,0x3f0104987e66045766,0x71fc0863661fc0a618,0x813a7f100530fe0533,0x3d023b807a047f029,0x5efa0410f5f40821ee,0x9b1ee0897cbd0454e,0xa07f04a0bff4d8b7f4,0xac4bf045fa5f8738fe,0x104997a0824c31fa09,0x317e09f17a09f063f4,0xf8b2822fc28c117e0a,0x44faa0418df0412a5,0x12627c1260c6faa]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 221 196 [0x2457de06416b703182,0xcc00cb30e4d032803,0x986bac0c900c700cd0,0xfeb677d033cb019c01,0x34c03480344f183ecb,0xd600d53c181a82b60,0x550364b7f40d800d70,0xc15b7b2a06d806d1ef,0xcbc0d50c5fc0cf00d,0xe8068806901035837b,0xbe01bc7a06d8069806,0x384f266081a801c001,0x7210e0719eb703880,0xfe0740073807300728,0xe03b003ac03a8168ed,0xfe1e5e0709eabff7db,0x86f43ee5e071062fea,0x1ce7a103903065e071,0xb7f9bd03a0753fa7a8,0xd5df01d405556135ce,0x81de27e81dc59503b4,0xba3ff697f7f81e06a1,0xd97ab03d003cc97fba,0xf83da75fc0f600f51,0xfb3df8d3fe981f238,0x7688edffdaaacf74,0xc5bd0783affd81e078,0x10101003503fc6781f,0x270410040c040875dc,0xa082960ebdfe0f67ab,0x169bddf50418b7]) (by decide+kernel)
def stopd7_5:=stops 40 [0x3b81080c7f000418ee,0x31fc1620831fc08406,0x40c7a820818f70480,0xfc514317e083543dc1,0x62dc1360c7b8612d2,0x49863f01060c53ddb,0xe051831fc09f063f01,0x18fe0a30418fe0518b,0x4a97c2ca08be0422e,0xe540831bca81063f81,0x63f81260c6f024c18f,0x818f6041ad1fc7010,0xc082063d01040c7e02,0xc7f020c60fc041aa1e,0x863f81062c7f04b820,0x2d3f85141063f810c7,0x63d81061ed3f81061,0x830629ec09b]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 293 239 [0x7f1ef03e07607a856,0x72e08400839a820c2a,0x4abdbf82127a66ffef,0x50604145ff03d81ff1,0x87008680860085808,0x8f7044804440440efe,0x3e822a7b082287a089,0x8218580ff011701160,0x699f43040077f2c397,0xb00898086808386519,0x808716978202065e08,0xa1e855ebdfd5d5c079,0x2225810201100ddc07,0x208022e7a08189fd58,0xd81183d04480420978,0x11a25fabbe823207a,0x7e823802367b74118,0x8f9ecbdd04780474b,0xe47d78fec12101203c,0x4c09216048c0fc1def,0x4e024c6b677d604947,0x4ac082540252025002,0x2525811b3db02587b0,0x980097809700969a8,0x4a4f42099009480988,0xd04d004ccd6c104700,0x382c09b9ec13601353,0x9d809d1e82727bf41,0x4f404f0b0272026c6a,0x8f1ec30fb04f833a10,0x25a02541812403f360,0x20280027e026602640,0x28a028802860284028,0x402920290028e028c0,0x29c029a02980296029,0x5480544082a0029e0,0x5c055805540550054c,0x56c05680564056005,0xe1865e0ae80ae05ffd,0xb0827802bc7a137b2f,0xa5009e9ec3e82be7,0xa58d73efdd60b080b0,0x61ac16401632c0b100,0xa97ff414d1667df60a,0x642ffefb05980594f7,0x32f04d004b8046804]) (by decide+kernel)
def stopd7_6:=stops 40 [0x418584fe0431a18fe,0x1ef0418fe041b218fe,0x41861cfe04187c4fe,0x3f8106dc7f440418fe,0xc1fc401063f8324106,0x820c7f020ce0fe041b,0x21077020c13a7f042,0x20d73bc2c40023f80,0xd000921fa0014e3bc0,0x2a05e800540fd0490b,0x441a77800431a778,0x7785580047782a45f8,0xe04778208b2fc002dc,0x13c3bc48c0023bc05,0xde78117e0010989de0,0xdc00104e9de2be0011,0xef000901dc1620011,0x1543bc002087680041,0]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 190 359 [0x330728fe9bdecce7d2,0x572633efd4494be426,0xd25b21a99f7d97c843,0x4ae4b67d22d9879f48,0x5725b3afd9425e94c8,0x725f48a12b98f9f482,0x1c8d6ab6b797124c26,0x17f93327e2f264dfc9,0x497bd1797b4ec4d22f,0xca595a298bc5c3e662,0xd2bd2cd2ea7e4e2694,0xf18932468b9e9f3d32,0xd934734c9d993af8a5,0x9179c932fad87472b4,0xb4f95936b72172f7f3,0xb297d8b0ad7c54d14,0x328b1a32a8d5af06a9,0xfd10b978797ba71262,0x16b797957fd7c4]) (by decide+kernel)
def stopd7_7:=stops 40 [0x3b40024877800460ed,0x81da00109b9de00124,0x9695e00514af000a,0x29de01b15e001363bc,0x1523bc007395e00106,0xef012811de02915e00,0xef1130008ef000829c,0x477900008ef000822c,0x953bcf0c0023bc01e0,0x23bc0021473bc0020,0x11de0010489de880,0x821f800105c9de78a,0x41ae77000460fc00,0xdc0014e3b9a0004770,0xfc000921f80010549,0x1a77000418a7f00054,0x1a770ac80047700043,0xa47f00042c27700044,2]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 265 377 [0x2c0be1cde17a64a983,0x34d894a2be8baaf03,0xcc2f4c5e70e6dff062,0x19715b6c49d0bf50e1,0xe26bb0664d634c1980,0xb1255e246a32ce85f9,0x5ab9831c37feb68747,0xc19b2bfeb6212819a0,0xfc2fe7545d5f1cdbcb,0x9a2cffec68bc13e874,0xce80ce16ecf9a4eaa3,0xc0d080d000cf80cf00,0xe6cb2c68d0688966d6,0x68b8a2795d45cd1bf9,0x2a0d200d180c81ef2b,0x2e126c4752646d034a,0x34e02fe191dd834c03,0x565ff8352030403500,0xa3993b23c41981bf83,0xd680ca00d616e0fb5b,0xd780d704f2e0cd00,0x3645a6d65ec0d880d8,0x78be0da16830a03660,0x6d84cc0da9ee70644f,0xd00dc80dc12dd06dc0,0xdf00de80de00dd80d,0x6b6d2c1c0133260df8,0x626aba0e100e09637c,0x41c501c43c6b5a5838,0xe4960720071c07187,0xc13f076f260e580e50,0xcb071006d84c1cd01c,0x73805ecf18db55b5b,0x3a403a22a0e800e796,0x406dc54136b744da58,0xa6e87ea79074c47071,0x3c6]) (by decide+kernel)
def stopd7_8:=stops 40 [0x477009408fe0548be,0x813b82ac0023b8044,0x10459fc0016e3b8002,0xbc08ee200011fc00,0xb80027877091800477,0x23f8f022f80021313,0x11dc0021411dc880,0x7a9dc00104e9dc2be,0x749dc00105c9fc001,0x5d0ee007011dc001,0xd8001043b8002b4770,0xee0019608ee000821,0x1183b0002307700055,0x490ec000921dc00,0xb0002a077000426e77,0x8ee000ab1dc001503,0x58ee00084ccee09700,0x50477000431e770004,20]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 379 377 [0xfd6839c23cb0cbd4dd,0x7071806e0075407504,0x7e352c83ae5a0eb16b,0x541da3df6076407609,0x5a2ed6f2c1dc0d076c,0xbc0e401a66838e0372,0x13960ee00ec00ee89f,0x1df01de3c6b65d81ba,0x7aa1d81e201e101e00,0x7aabef960f200f19ef,0x1e83765a583cc03ca2,0x401d32c0e680f380de,0xf407a407a00c1d701d,0xc03d603d003d427e06,0xdc1ed01ec258392037,0xe5be303dc51c83d25a,0xa0e500df8adade583d,0xf89e072c0d3b03e01,0x80fa00f98a83e47bec,0xe0b707dcb03ec1a0fa,0x7f007ec07e807e407,0x7fc07f8541fd2d6f6,0x40604040402782000d,0x7150818f7840a04080,0xe1041607f807d0d420,0x3408301610581050ff,0x8440840083c083808,0x85408507ff084c0848,0x10c810c010b810b1e0,0xf010e810e010d810d0,0xb81108110010f96e10,0x11281120111811100d,0x501148114011381130,0x117011681160115811,0x981190118811801178,0x3507ff821402082c11,0xbc2382ce4237023602,0xfea1bffdadc5da5eaf,0x1d8a84741823907fbf,0x1f811f011e811e16e1,0x243024202413c12001,0x8803fe03ea0bd5f7d8,0x48024705848c048a04,0x42a049604947824902,0x93405ec09100930b0,0x4809440940093c0938,0x71406580950094c09,0x640960095c09580954,0x9740970096c096809,0x8809840980097c0978,0x9434525e0990098c09,0x8583161330657df609,0x2c11c8184ce04cc048,0x4d404d20242440268,0x13681360a84cc04d6,0x390138813801378137,0x1609d809d49fe13981,0x4ee5bdbde1228105,0x3d813d1609e4b7f04f,0x4fa04f82a123010581,0xef09f8b5b849e04360,0x7b41408685002a13f9,0xa0cb050404a004381,0x7ec0a180a140a10b7,0xa200a1c]) (by decide+kernel)
def stopd7_9:=stops 40 [0x87b4ee00084b4ee,0x7001af04770004d8ee,0x700041ce77000418a7,0xd93b80522b8002a47,0x1f13b87bc0023b8002,0x823b80021873b8002,0xbb1dc025023b8005,0x19e08ee000829cee0,0x86e4ee1130008ee0,0x19208ee000822cee0,0xb8002f077100008ee0,0x8ee007811dc001383,0x1cee0008254ee3c300,0x8ee001aa08ee00085,0x2d0770004122772200,0x8a0011dc032023b800,0x118b9dc00105c9dc7,0x5f0de822f812cf97c0,0x4570004]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 404 649 [0xc6a2719d99f7aa56f6,0x8ffb1ae73b72a95add,0xdc8aafbc595bd0cea1,0xc1dbabe27996aeb866,0x97abef2ae342cac3ff,0x9a6a28b475597f9af9,0xb645e8ed2035eef92d,0xede925995b9406ad67,0x9548f6e496c9bef56d,0x58d178690d78591391,0xde48a8e7b24ecf2665,0x92994192b5b916467,0xf795bd91aa9b92028b,0xa54b62b746aa6e480a,0x7bec40d6a4ce67e482,0x72f5b953459d33e4a9,0xd5296c2cd27f9a5928,0x724650b57de5eb72fb,0x48ca17aabefb72b1b6,0x2f8c557de9bd5adece,0x45f7ab62a7942e1cd2,0xacf88d254bde5b11c9,0x21a89ba37fbd5b7b13,0x7cf926abc2cdaf9d19,0x9cf921a89aa27aa56b,0xb13a48648a697dfeaf,0x9bbf25157bcad6e5b7,0x66efc945456b7f793c,0x2c5928e898a2f2ac51,0xaafbcf653648ffa7d9,0x4bef7ab623e28a5f18,0xcb775c73a92a5efb11,0xf16562d68d6e5b12b,0xf7f4c90945ad5b9b34,0x8b1728f63250e5ed19,0x5b1788b6e5f242cd64,0x5eb722ab7326056b6e,0xc927462512aca39274,0x525f29336b75b922d9,0xff7bec487514be37bf,0x5181466d0beadadcbe,0xa5a4afcddc9391d44e,0xe0ec9f8de22fb622d8,0xd5bd98fa6428f6a1ff,0x2bef636ad6ea9ac8]) (by decide+kernel)
def stopd7_10:=stops 40 [0x460264fc0410264fc,0x8104c9fc08314264fe,0x8104c9fc40104c9fd2,0x3f8217f2f4107797a8,0x8ac882bc10db97e216,0xef1230420ef1041a57,0x76820ef10768210f0,0x420ef10b10578217f1,0x820ef0436e20ef3010,0x84543bc1041076820,0x95e28a20af0420c1da,0xd8415e09b083bc4096,0xbc407395e0840629de,0x1de0840539df281083,0x12277a20420ef20084,0x4fe5e85882087e8210,0xf42c5b17e083c4bd04,0x45be5e821152]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 175 775 [0x3d28c18592e5e3ffc5,0xef7a7eb70c304fd6e5,0x4c30f3c418716e1869,0xe5c7db533062032d46,0xd5470c443276b6bed3,0x130312202af4b313d3,0x998314196a31bcdfc3,0x901540356f2ccaf8da,0xfe8029bf9ac18b018a,0x32a18c018b92f7fe95,0x20b7bc3cbdfea578ff,0x7f6bdac2b498634063,0x3557bf86362799ef46,0x5993fd6593d3d1c31c,0x537cc8fabf54afb3f7,0xab7d615a4c31e031d1,0x320031f13b7a799f9,0xc900c8cf7d83220321,0x703190326032513b70,0x6b67b86503dc31d032,0x49676bebbf0b094fc5,0x51e865430549bef419,0x2d5d581a4df6a4fe19,0x7a]) (by decide+kernel)
def stopd7_11:=stops 40 [0x3f4114297e2e608bf,0x200901bed9017e0822,0x5044f8249f2fd5fc7f,0xf4104d97c086849f17,0x7011f671b17e701043,0xf0b76008b76008bf94,0x8fe0ac15e14a08af05,0xa08cc4bf0434a5f2c0,0xd17f684b4bb0412d1f,0x7f0580bf940ad1f6da,0x717630117630117f80,0x27e10227c4bc117e09,0x2183d432c1043d411a,0xe0821fa0820549fa08,0xe28a10bf0410b1fa12,0x209697]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 227 395 [0xb9f617432c2c10cac2,0x680c800c71d73afb2e,0x91ef6ce83e27a19619,0x741f33deb3e5e3ba0f,0x865c03f67bd978fe8b,0xf619780fa15b21970a,0xf61586627bd5c60cc0,0xeaacf775eb67433201,0x33403332dd7a83ee27,0x55c850c26a83f027ec,0x4f9ac0fd8986620660,0x6b60cd4b041fc3deaa,0xd75866c03fc53c866a,0xa619c0e866e3a1000e,0x219c86ba5ee840252c,0x808f51cfb2f70433a2,0x78067623e599d0cbc0,0x19e92dce866c040606,0x43c0c91e867e067c3a,0xe3b834003360317020,0x2034105866638dfc4f,0xbf978eeea1029ef434,0xf03267aeba1a19ebbc,0x3eaebbeacf0c600818,0xa9bdddd081cf7acff1,0x8acb742083c1a21edb,0xa28653b79ffd5961a2,0x7d843471df84346020,0x50d207059e2c20b27e,0x1beae070f91f]) (by decide+kernel)
def stopd7_12:=stops 40 [0x4f7440821ee1039cb7,0xc05e820980fd041024,0x3e4602087e82c05e84,0x8b8f9041171fa30104,0x76102087e82305e820,0x68dd0410d1fb081043,0x2087e8218f087e8208,0x3da7e820825a7e8a28,0x1ce7a8d782087a8208,0x2c27e8218d087e8208,0x2087e820d9087e8208,0x30e7e82083e27e8f78,0x4ec7a85082087a8208,0x41371fb101043f410,0xe900410fd0c90410fd,0x21ea082383f4104f07,0x410f504104c4f5bc08,0x82087e82081227aa20,66]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 296 524 [0xfd547869215bfec3c3,0xda0d2833a19d964c2e,0x34e034d034c034b08c,0x9b410d3c323e5eea3c,0x25ee86a406a206a011,0xace4cda34283540353,0xd5c966d435603550,0x5a035008cda0d640d6,0xb41ae8e9835c035b03,0x780d680d440d2c2319,0xc206c006be06b66b0d,0x1b181b101ad0466d06,0x64034c08c66d7a1ad0,0x75048c1b312fc36503,0xaefc21b401b3810b86,0x34d036902180c66d7,0xf86d80436b036a0368,0x900864332bd8436d1d,0xda00dbc0db80da00d,0x4e021a0c65d7a1b701,0xcaa0dc054365036203,0x5c06e406e26bec21b0,0x61b981aa810e064d06,0x19141bb01ba860dd0f,0x3d06ee066a06ac043a,0xc21f130d1057e10f06,0x86d406f206f006bc23,0x8800de8565861a28a,0x6837b3deef64c6ad5d,0xdf0088831293bb931,0xc3a0df80abafb0df4,0xc2a08437f03460223,0xb5f61c001a38efc224,0x1df842260c10894306,0x6a77f2c38303820381,0xe006d806b623c2271c,0xe144ee64c0a0e10086,0x845417d56f25fd7b0,0x1c0870c045617b5afb,0x581795afdbbf0e200e,0x7120422d0bbad7d84,0xe2c34bb53b590e28f,0x2302be480ab7ece6d,0x71a07187bd4319030b,0x3bf0d980d800d5c478,0x389038e021bf0a86dc,0x802310defb961c792c,0x91035b21c805d50435,0x27ec39203]) (by decide+kernel)
def stopd7_13:=stops 40 [0x6e089ccbe0410274fd,0x22a92fc1042f432db1,0x822fc9a4117e5523f8,0xe5ca08af17904578bc,0x2f81540913dc39ea16,0x119307e36305b82119,0x136307a824a1307e02,0xe401183f41180c53d4,0x435caf0478e5faba8f,0xda027877820c72f856,0x21092dd9022dd9022f,0x332fc114097caee3f8,0x2a5e1de15241a57823,0x45de2045fac38fe08,0x7c08f24bf043465de2,0x5045f84bb62fc108d9,51]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 162 915 [0xe7d4c30bad51d52645,0x7dcbc7f98bffa5e868,0x828d1cd3ab0d4754e8,0xd33a9f9cafd07d9ae5,0x3bdd1f3c729dabd5ff,0xd3edbee597d4ddf698,0x646354cab2ea675b58,0x2895ea4d0e7daaafd2,0xabdadbd7728d2dd257,0xfad812ef8ad37a5673,0xdeed297abbb5ef51e5,0xf2ddcaf0bfd755776b,0xf5893ed6c1dad17ea8,0xbdeb9d9fe9657b6eae,0xa9557bdb43eb89d4aa,0x64fe10495acdad6e3b,0xeeb]) (by decide+kernel)
def stopd7_14:=stops 40 [0x3045b820b32f96247f,0x58bf0570b70570bf0c,0xf054965fa20458df6c,0x8f2ec110b93e42a089,0xc8c797ed863cbf1451,0x6e4c608bf1456c5f86,0x70457823f92dc98c11,0x7c794113e09accaf2e,0xf87e8fe1363f822192,0x97ed66379318ee4c63,0x4b4bf1ed12d2ec1526,0x4bfa51045fd278fed8,0xd4822fce04117ed87b,0x96e35ed8b704b565fa,0xc2c25f8c6b62fdb073,0x1b2d8bf6]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 170 632 [0x1a396b754735ce97bd,0xe875b7b960e1b493f6,0x2d50e880ea49fa1d10,0x9f40e88078746075f6,0xc968d5583a403a31d0,0xc70e9435ccf0dc409f,0xa60372028025a334cf,0xe980e94d7db83a703,0xa8f61d48cf0a040ea0,0xfbaf5b075807562b0e,0xa14209fbb75ea14189,0x875406e8231414309a,0xa1c4d17a5759adff29,0x4409a2d410eac0dd40,0x56ef6d5621d601bb01,0x1831b236706381c346,0xd7ad83ad5b83a72d67,0x4fdb83a81d0a300cf0,0x7bd875c3a1a19e0eb4,0x42b2e587620760075e,0xd7960ecc0eb8f7e876,0x76833c214688ad261,0xed8d7d876a]) (by decide+kernel)
def stopd7_15:=stops 40 [0x72fdb0f897e3ded8bf,0x60913dd1026c7bb618,0x5f9c0b62fc1362fc13,0x52b97f4aad8bf6d4a6,0xc5fb6ec5b850b62ddb,0xbf0c96c5fb6dc5fc46,0xb76ce0bf6de0bf20d8,0xe89b16ed84c4b7bcd8,0x3a5f842b62fdb04896,0x22fd62c117ed87f6c1,0x4b208af6b50457b5a8,0xe2b218a5f87386296f,0x418a1227b86290697,0x72f8ac4113e3d2089f,0x930e72f44647f1190e,0x1e90e727c24c7f0]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 148 929 [0x89d4775afb4fe1ef92,0xd3f876c7b0edc44a82,0xee4d5cac3b835b6b64,0xcb76a9fd3f843ba3d0,0x4f34ff2c3bc03bb13f,0xb83bd3dd7dbb5f7cf,0x877e6becdfda7f0ef8,0x1ec84a81ead35b2e3e,0x8870e8c4fe1e081e0,0xf72c21e192c3bf150f,0xc613d7d878a0788461,0x910a4fe156e4c3c703,0xf9d2681aaff6f193f3,0x994fbc7a7a157b4de,0x200ecc4fc1d89eed97,0x50ba4fd432bdaa610f,0x42a93f6d070ec84f9d,0xb43b203b1953261575,1]) (by decide+kernel)
def stopd7_16:=stops 40 [0x5f900e72fcac439c9f,0x3c3bc564634af054b6,0xd5045b8ea822fc5641,0x27c954113e08de4b71,0xe2be80fe18e3f8237b,0xa578ea8ee3aa3f8acd,0x8841a57d2e8fe2c241,0x7e08585e1de0a97cbf,0x4365d86e822ec37411,0x8f786c93e0a984bf04,0x9fa63045fa2041b26f,0x5e5f9a4822dc61c7c4,0x3fd328fe090bcb7048,0x8828227c105397f4ce,0xa97c082d4bf042ae4f,0x44d65e822652f4105]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 183 969 [0xe256fdd27adbdf4826,0xef513ad8a4fa5b9f65,0x655fcaf7bb513abfb5,0x733f55604da133f75,0xaf377a1b659a3632b1,0x8f3b0b54bba89a3b5c,0x5ad93ced96772494ed,0xdc8f2ea5d46f1dcd4d,0x65c5472496d5b32533,0x34b297d4b99a88584d,0x4f249753dc9dad826b,0x293f629d6c984de493,0x49fa1d6dee58386d4b,0xdb5cbb5dafd543aa57,0xe396cb3e86754a6ade,0xd978e2f54a2adeb3e5,0x95d2c6a35a67e31a4d,0xe2bd775b3e92d178bd,0x5749fbd645a52575e8,10]) (by decide+kernel)
def stopd7_17:=stops 40 [0x77a3f9338fe0899cbf,0x657822332fc6ac115e,0x113697a08624be0446,0x358ff4d23f823832f4,0x17e09634bf0460e5fd,0x3d045f026b92fdadc1,0x928cbfa6f1fe9b47f1,0x2015608fb8809e1de0,0x66e08bfa711fcdf47f,0x27d8ad8227c644113e,0xe5f827810277900410,0xfd398fe083fcbe041f,0x23cb2fccac117f4ea3,0x1cbd042da5e82d85f8,0x7f0df1fc106f97e084,0x79c]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 168 684 [0x8199019108753bec9d,0xd38ff68b75b135c19b,0x9ef5b2c3d803d73de3,0xbb05d63056021941ec,0xf5ee15889fb7b87047,0x741961b424fea1591e,0xfa1c21e0f68f056821,0xf6d4c3187b807b6261,0xb4b352b30f6c8b0b56,0xd6c13583dd2d898d3a,0xbc5a6346accf31a556,0xf83de03dd3dc668507,0x1bc95ea61ef8ebc949,0xedb5b73d3b6d961c28,0x181631e422bd426b5e,0xe26a0559da87c03a19,0xb207d29567877a058,0xf53d54eb3df4a8369d,0x64867d20f49fd39d4e,0x70e2a1968192018681,0xb67c51f57079c07380,0x8802ca13eab6587c20,3]) (by decide+kernel)
def stopd7_18:=stops 40 [0xcbf339045f9005a0df,0x17f4f23fd3b8fe09ae,0x2706f9e6822fd2941,0x7f0e5045f072822fd1,0x4bf04f0bf56f1fdaf4,0x219f2f4108697c0843,0x8fe08c14bf044565e8,0x2fc10f997e61e3f982,0xea08bf048465f82227,0x83d5e1de10a09e1de3,0x5e822752f8113a97e0,0xd3d8fe08dfcbd0455e,0x10e2fc7e4117f4fa3f,0xe5e820af2f410e2f8,0x3f8938fe0849cbf041,0x90]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 220 994 [0xd7696bf475b0a517a2,0xb4b9b79244e9c1d6d6,0xecbb594e1cdea77c54,0x76d478ebeda1df156f,0x6bc6f4b4e66af43acb,0x7597adbaf6676dba99,0x7acc69d40f5e996bd7,0xa77dc0b4efbb606ab2,0xb6b9589ae166957a64,0x1d663af4074ef70255,0x80a891cd67deb0153b,0xd8def6418cabeaf7cf,0x7bb94c3f7647343ba9,0x86d0a70157a680e8cf,0xf8e693749d40ea5995,0x54e6ee4c3a8f6b1e0,0x7b3cfea2f17bc795d7,0x3accb6cbb1f064a4a0,0xa40af5d94b3c27331a,0x7f23fb763918d483d7,0xcf0dab3283d27ed9ef,0x69b4cfd9fa0d59ad3a,0x41aa05a90689df79ad,0xdb171b2f2cf31e8e0a,0x61ca0b5eed67]) (by decide+kernel)
def stopd7_19:=stops 40 [0x52fc58c115e086ecbf,0x88a4bf0446a578223,0x45f8fd822fc12ca97e,0x111897a084e4be6bf0,0x408ff4fe3f822b52f4,0x8fe35208be1fd045fd,0x2ec334117750a3fd41,0xd5c47f0479e5f82089,0x6d97c0836cbf57d1f,0x3822fca547f2931fc1,0x7667608bf1f7045fa5,0x50e3fa54842fd2a6d1,0x25b95cf42dcae4e16f,0xe70a17e57338b76857,0x32ca16e50216e52d17,0]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 154 747 [0x3f103f03de3d3b7e4e,0x7bccf0da1e192c38f0,0x4cf758c17789dd07e4,0x7bb79c17881780ea75,0x799ef550bc84fd87c4,0x1c17a16fb706d0ea1,0x51f58d30ec1f392c39,0x78807221ff49af751c,0xf140e483fa935eaa58,0x9eaccfb75b7a1f4010,0xeacd499f94f735cf75,0x930359abd4c3f31dce,0xa01ca0bc52b2c3c603,0x4bbd4174ea74755a1f,0x9e7dd5add65872a2cb,0x6c3f52db959bb83adb,0x3f811fa87ee383f60d,0x7a2c3f915723f5d6ac,0xfa07d587f807f607f4,0xcb8793e1ff81ff0a87,30]) (by decide+kernel)
def stopd7_20:=stops 40 [0x2e50bf2860b72950b7,0x52fc8dca17e50b17e1,0x13e509f09f285f9431,0x85b9414f27ca0a797e,0xb729d8b79450b70a12,0xe53717f10a17e5029c,0xa782fc8142fc324a17,0x1942def142dca382fc,0xb7282625b94785b89,0xca04896e88a16e1aa5,0x13a5f842942fca682d,0xdca07396e12650b728,0x94e85b9c285b940e92,0x850b7281ae5b94b45b,0x502a4b72938b76]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 227 1024 [0x4fea65ea87cb62cbfd,0x9d51e8f0f84959640e,0x5ab3eac91e6ee5482c,0x4ab717a4aca1f0951e,0x92d5d20f25483ca14,0xfcb0ca5574937f413,0x54ca7d3f943967c952,0x87e5b3e1fb4959268f,0x6eaa87d5b3feb2692a,0x7bad47ebcf2d51f6e6,0x1e6fe923c83e5a8754,0x52b1ad9712f48baa3d,0x18a53632a1f565e87d,0xbd4390f923c1f694bb,0x592642e92a84be4a1c,0x9b481e1d41eac83f49,0x96d29ea8f2c6472e47,0xf4aacb5f9f65851e5e,0xb7a94b839f49520fcb,0x597a2f2da5e9552c72,0xb4bf4cacb47b66b6]) (by decide+kernel)
def stopd7_21:=stops 40 [0x9996e12e50b72958b7,0x5b94a892dca162dca0,0x18a96e52a2cb723728,0xb7a8f285b94a8d2dca,0xa932dca54896e50d84,0x6e13e509709f285b94,0x29e4b9414f2dca54a9,0x96e15650b78850b728,0x864942dca6e2dca040,0x94705b94f05b90285b,0xe96e2be50b7085285b,0xd41ae57940f52dca04,0xb715faa215fa82a4af,0x11ff509895faaf15fa,0xbf504e95fa8214af6c,0x6a0e92]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 240 1089 [0x797b2cb50f9076917d,0x5483f2d964b1f2acb8,0xa992b2fb8925967f52,0xa92a41f56cffa1fb48,0x41b4c975543f2d9f17,0x87d52b18b6965b3cfa,0x4bb18b6312a41f565e,0xc99cfae721f07f3f69,0x1e54d594595522c3b8,0x87cacaf2c320fec3c8,0x14a5a4f3f693594592,0x299b481eaea0f565e9,0xfda50795c96c975279,0x4ee532b55a6caecfbc,0xcaa907d59165d8d6ea,0x967f252c9e6d56499b,0xaae59a6125890ffa4f,0xa3cda1f2f487c9f2c8,0x3b6c62cb4595594c85,0x92b0f8bf6cbd4a517d,0x37a71fbfb5b6965e17,0xed8cb966b65fdfdfcb,0x94768f5f7f2c5f8cb2,0x2fb]) (by decide+kernel)
def stopd7_22:=stops 40 [0xd568afd5d0afd470af,0xaa15fa832cafd410af,0xab15faa815fa8c15fa,0x57ea1332bc25f515fa,0xfd528afd414257ea2c,0x54b95fa829cafd5d8a,0xafd419257eaa992bf5,0xafd4e0afd5e0af21a8,0xd52bf554d95fa9b04,0xafd412257a2d457ea,0xf554f95faaa74afd5a,0x58af1ff30578ff842b,0xca8a2f87fcb15e3ff,0x47f4a2428fe2dd145f,0x84317c8890a3f88121,42]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 145 1174 [0xefafbfb2a697bf2d73,0xf58a59589528cb9f8b,0xf7f2ed2f56328e652f,0xdfc7eff58ec5cecaab,0x3e5f728d593a6d2d4b,0xdf7f7f1c4bdffbd39b,0xfdfcb37a71fbfd63ce,0x7feff528fc4f8fdffd,0x9cb35b2fefeff38f5f,0xe5e54fbfc49460f57,0xcb2f544dbf7ce3b44b,0xa7e296d8f5f7f2c5f8,0x7474809c3c9ba04d9e,0xfbe4dd202]) (by decide+kernel)
def stopd7_23:=stops 40 [0x1170c28fe0a30c28fe,0xa3f8504a97c2ca28be,0xc28fe541851bca830,0xc7030a3f9306146f26,0x87b040c28f60d6851f,0xa3f825c30a3f830aa,0x615b8fe881851fc18b,0x8806147f06486147f0,0x8fe0c29c1fc185783f,0x4be0c28274fe0850c2,0x51dc0035c51dc002f,0xa91477001538ee680,0xc0220a3b804a147f00,0xc0050409dc1560051d,0xfe002822cfe002b71d,0xa3b805e1477100028,0x989dc0053c3b848c0,0x440051fc78517c005]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 151 1206 [0x362f4c5f4825b78c62,0x3cb576ca9f42a9094d,0xfa412ffeec948f2312,0x28f20a3cb508787a97,0x41f4b5a3cb50972489,0xba4ed570fde914a472,0xa4d574b634d6da5fb0,0x1f572f2656f58d2f10,0xdf3114d2ce64ad37eb,0x95cdeaf6eb1f965549,0x65b27e77e58a59241f,0x55df2f3bea865f1ad9,0x9f8832866c4f27d34b,0x892]) (by decide+kernel)
def stopd7_24:=stops 40 [0x15f0028ee0010a28ee,0x283d4ee0028274ee,0xdc002f4ae00282e4fe,0xee007051dc003a451,0x20a3b805a14770015d,0x2aa1dc0032c51dc00,0xb80241477003028ee0,0xb800a1373b856400a3,0x28ee015851dc0280a3,0x28ee00284ccee09700,0xa1477000a11477002c,0x50539dc005763b804,0x260051dc0033c51dc0,0x50459dc0050dc9dc2,0x200051dc0032451dc0,0x3b800a70770015e0ee,0xa9dc7860051dc00f0a,0x51dc0050a39dc00504,0x440051dc00354]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 300 1252 [0xf85f5b944eb1f2cb57,0x12bdaaeb1f9654c8d6,0x50c8a5b12b9a6f7933,0xa4efdbd80d14a5294a,0xb16a2f1163e5295c92,0xfff5a744a97b58fabd,0xbfd6216562549df228,0xbb13ccbd577c8b8754,0x65ccd1be179affa8f8,0x31aa73e164f2abbf61,0xb255df2f5ad462aa5,0x9b117d51559767dcfd,0xc33eaaebc51fd5df61,0xb6255d24b25e2d4a3e,0x9499699b767c95277c,0xa3eefaa52ea2e3fe3b,0xaefb3f6d55c5aaef97,0xbe55df37eb1f5717aa,0x3115df54a6f2759f18,0xdf563f6f1bcaa93be5,0xc7d5fd0f3133ddd1bd,0xd5277e1e7de4f54bda,0xc7cbe2c7f5224da7c2,0xed63e4f2195777cbda,0xf9ac9fc916c5172b25,0x9df2f13bea97c62aae,0x6e0f2b47ec62439254,0xe5e5f977e0e4a3f633,0x2f1163fa921647250]) (by decide+kernel)
def stopd7_25:=stops 40 [0x70015a0ee0028244ee,0x3b8f1400a3b8064147,0x27c00a3173b800a0b9,0x3628be1a1144f8ba8a,0xbca3828fb382aa1fa1,0xa514578af85bb0145,0x851f634a28be1560af,0x8bb1828bb1828bf956,0x8fd34289f84289f5c2,0x98a2f9104147b842c2,0x8af269145fc6145f13,0x40913dcb94515e2f22,0x5f52145f08c8a2f855,0x28424b76428b70c714,0xfc2a453c3bca04517c,0xd18a2ef10a2ef10a2]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 256 1369 [0x9067164bd1f2541e56,0xbe758fa3c9170e7164,0x2fbbe5f1bc2fd24864,0x33ef17d5d63e5f13be,0x2af75e4a62c250e7da,0x635eeacfb2f9a952d3,0x47545873ed3934ea5a,0x992e746d5914ae9499,0xfd3954d6a4ed96ba73,0x2ed449e9caa6b52648,0xbdd69c9a4995f4499d,0x26cd12ef4ad954d28c,0xe74d2f464b35de9da3,0x4dcc3a36a8cbc52be4,0xf3728cbd510b2d3927,0xcdba32f34e775645cb,0xaa32f15a84df4e7d97,0x1e6cd2ef41d193168d,0x5362bdcbe29cf92d29,0xf15eeb97bb6b4b3e4b,0x4864b3e7c5a84d9af2,0xc566e9b4e735e69c67,0xdebd9602f9a33e862b,0x81412017cf5db4daa5,0xa4eebd96ae99977ab4,0xa76c8d1162fd5db4ea,0x3b15b4ac48c56d1958,0x5e849d8b39a794eb78,0xdd7b8b26651bb56a79,0x30e7d54dca969]) (by decide+kernel)
def stopd7_26:=stops 40 [0xa2dc2cc517c23628be,0xd116146fdc145b8618,0x15d97a37e28bdaa31f,0x7f142ae4f8828a27c5,0x1ab145785a8a2f8c64,0x9145f5528fe288ccaf,0x87789e8a2faa9c7f18,0x651fc80558a3ee20a7,0x27cafc517a32628bd3,0x8204fb15b144f8c88a,0x3f87f8a2faaa47f202,0xf6aac7f202b41be536,0x4e0df2c1145e8a58a2,0x2f4394517d55a3fa21,0x96fc7f1457a5e8e08a,0x868a2f]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 198 1029 [0x51898afe23cd611102,0x90970f08b147c47aa2,0x129421480d5512cc12,0x184153599d14881600,0x6105c14903082c0a46,0x18418052505cbe2530,0x2b882b58cf8a4c094e,0x6ef67ed160888b026a,0x29502c21e160cf42ef,0xfed1614106447cb8fe,0xd77b14a889858611f1,0x8e76085d2c3b0441a0,0xd99896e44587130ed,0xa89a81be623e02c382,0x5811f430b1009aa04c,0xfc447f0c6888fc2b13,0x36056224006135c172,0x626c9cff3120416201,0x4f37eb6cb574e3cf9,0x3ea29d026d0263825a,0x83a3858a058925f8a,0x4107817ae58a760952,0x1218f453e131320121,0xa840b164620f829f9e,0x2c42013b632e58b180,0x1aba989b6262109687,0x10dc26e869626e0211,0x7a18e7ecc]) (by decide+kernel)
def stopd7_27:=stops 40 [0xc3bc7d4517e287ccbf,0x4ea28beaaf1fc21453,0xc28be1291fc7e4517e,0x2fc21c517a15e28bd1,0x88d4af16314578a1bb,0x28be5c51fc7ec517e2,0xbeab11fc7f4517e272,0x892ec334517635228,0xb145f2de8feb823f8a,0xfcb0c517a23a28bd0d,0x457ca247247d8fb8a2,0x91f917649b0cafab32,0xaf0048e57923862fc,0xfab51fc91fb17648e2,0xe012acafab71fdb0c6,0x425595]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 221 1059 [0x9be0b1a173c4de224e,0x8b1e0b1c46425c1130,0x164027076a66306ae5,0x138847896a03c55033,0x58025f15dc16441544,0xbe2c991345921507b8,0xc91f8eef6ef078b164,0x6547459425f4712a88,0x2bc02ac02cb9e16581,0xe2f5ceb3f163097d1e,0x3247ba2a91ecbe2559,0x664e162a988f544ac1,0xfb4598091f2edf8aa8,0xf62ac1134b166447db,0xf70ab2664eb4be58ee,0x68cc9c2c5061624b79,0x419858e258bf1cb15,0x4e404ca25892426245,0x394132c124c4c48b08,0xf5976b84e60de163c1,0x6812302574d5133017,0x267024684acb17fd16,0x8048e3d97ead09ce26,0xf5dd13a41240e7b84e,0xb8fab9df46859b3d4f,0x8b386be6ac75cd5a3a,0x510ab77badcaa3ea6f,0xebaf6db29caece322f,0x789f]) (by decide+kernel)
def stopd7_28:=stops 40 [0x12fc6cc7b94d8a48fb,0x344afe41a25fac0d,0xbf0b10d12fc406895e,0x8ee2fe206897e80344,0xc806897e1921a25f86,0x44bf0d1705f868f82f,0x654b70d109d2fc2143,0x7801952bc654316fe8,0xca97e32bb8bf195105,0x5ba20af19509d2fc80,0xe547fab91fcb76f15e,0xcaf4026e5f881372bc,0x7c9237f409b97f104d,0x4907e97ab04123b911,0x8bd20b091f6b02123f,0xe448fd41c891fc23e4,0x872247d84]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 109 1437 [0xffafdc46ee299cebae,0xe637b9c5d59a49cfcd,0xcdc9d710269e2937d5,0xa173ad773edcc53ae3,0x5c450c6e71be3c9d2e,0x37aa9ac4e904b9e6b0,0x15659bb5f42addafa1,0xfd3b6d4d527d757346,0x525e4ebdbe4ec48134,0x525d79024]) (by decide+kernel)
def stopd7_29:=stops 40 [0x4bf244be5efa0848f5,0x51922fc24c917a48bf,0x6247f26244faa244f8,0x2091dc103123d500,0x165f8025b8ef2540bd,0xa04af0048274ef241,0x6802460ed001091da0,0x91de009503b4024247,0x48ef004822cef0128,0x120b93bd1002477900,0x891882477877922f40,0xbc57c4123bc4127877,0x476877882476863882,0x4779808824778bf882,0x4772568824778db882,0x48c1da104123b50082,0x82414e77ca1048ef10,0x80824778]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 128 1459 [0xbae0cd9fc05c03aabf,0xb1b903f5f6703fdf6b,0xfe616184d97ff4b1e1,0xd78735b6d7f441229c,0x3ff5f593f6ba7eb795,0xa05fee86ac42c39776,0xecedec0bd9e176cc17,0xfef2f7bf5c17d3c50f,0x8abcc5eff11a4a1fdc,0xafd7b4caf232a68da6,0x933df557914de6db4c,0xaf2d7579be62162921,0x892472]) (by decide+kernel)
def stopd7_30:=stops 40 [0xe882412277a21048ef,0x8bd241e25e85884247,0x10123f45cc917e22a4,0xbca3848fb208091be1,0xa5245792f85bb0245,0x247aca2568fb2560af,0x2123f4212ec7a85084,0xc90848fd084b71fb10,0xf4212f07e900848fd0,0xc4f5bc1091ea109383,0x1227aa20848f508484,0x13a7e84284247e8424,0x93a48bd49d305e8424,0x7e902460fd246371fa,0x2125bb2245b923013a,0x1bf70916e18648b724,0x829227eaec7f4448b]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 115 1474 [0x95eaf44903cb5d5f4f,0x653af7634992cfe1d4,0x908495cca49671fa90,0x79f53fd7573c7d9d02,0x7f967f0170f5d02885,0x71fae3c06433f80b81,0xd71faf1f9fcba93a1d,0xd6f67f0170d43ea641,0xea4be4b3ffbb7c39fc,0x7dc780b8100b81a4ba,0xca9b1fe900c86b8f28,0xf75fb5bf8fb59d2748,0x6a75f6b6b]) (by decide+kernel)
def stopd7_31:=stops 40 [0x5245fd5e8fe4855c9f,0xbc6ac915e489acbd0b,0x9b4917b57e3f922332,0x9e1df5823f983922fc,0xab0c7f2015648fb884,0x489f191244f871922f,0xd628fe4090409f62b6,0x6122fd7247f0ff245f,0xd06f921072f76122fb,0xfa224e0dfac71fc812,0xfacb1fc394917f5923,0xf32fc911597a21a48b,0xe3ea48bf227245f921,0x245ed668fe10a49e1d,0x5fae58fe3f248bf2af,0xe24]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 118 1493 [0xd3f6bbb8eef78f5636,0xd8fd724e3f871faf1f,0xa7faf1abae60d9decb,0xf1826d628d958d8df3,0xd7ebfd2ac61ddd74fe,0xf2d32e2796ca0c93dd,0xc6d72a921928bd7e6b,0x4edafe9276b575d5d7,0x2efbef1bde3ed0e6d7,0x174caab28fdcf743fa,0x7db5dd0b3f1fe9c7ab,0x1c93194790]) (by decide+kernel)
def stopd7_32:=stops 40 [0xdd97e4821cbd1c48be,0xf2446a578b1922bc90,0xcf1fc7ec917e45248b,0x1fc7f4917e46248bda,0xc904497619a48bbad1,0x2c917c41648bfad31f,0x917eb9a3f923bf2fc8,0x2c5085f8fb922fc36c,0x72fcb14c17a58a10bd,0x7fad51fdb1c7f2c56c,0x8d965bb64982f6b5c,0x62bc804c15e40210af,0x1080caf2012c57900d,0xc57d62032bc80cc15e,0x2bcc13e95e109f2032,0x439927d]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 97 1453 [0xdef1a3e3dd8e0ff78f,0x17781774871770096b,0x7681738c7fbe0f177c,0xf1faf6fd30baac78f1,0x798f016c17804edfeb,0x35e6d7d9dec5e13c2e,0x1f58f5c2e562ed45c4,0xc1744d7748ba06bc25,0xbbb6dadf2bf5ef7176,0xec3ba2feba62e90ae,0x1790178c0ba2f102f1,0xa417a0179c17981794,0x5ec022f58e17a817]) (by decide+kernel)
def stopd7_33:=stops 40 [0x41e5dd6c8fe732609f,0xa3fd6d8fe41e689f18,0xcb7adf1ff11079775b,0xa0fd2ffd12297f7083,0x5bac2a72ffd2c087bf,0x14618fb58f8bff43ae,0xa5818df5822e18fb58,0x63b962627d6260c6fa,0x2063dc307e97eb040,0xd905818fb581aa1eeb,0xfa5f8eb862dd606f07,0x4af3cb0bf5890bf001,0x16043bc007e95e0091,0x7805890ef00b2a1de0,0x3ac02c0cf3ac02cac7,0xc1d64002c3ac02c08b,0xb3]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 120 1506 [0xed05ec05e709ce905d,0x1045e909ce8bd01045,0xf305ee3376a1878bd4,0xbb85f01c2f786eef40,0xf9fd45f1022f806fa9,0xc17b88f9560fad5f4d,0x8be60be477f17c417b,0xb2de2f9005d0abb577,0x9bebac5f40dc5f300b,0x8e6ae05e09abc43d7a,0x45f50dd43549ede0cd,0x23cc0be05f61302f45,0xbf0d17e4cc5f805f7,0x37317ec8f317e8cd5c,0xb5732781821bc0c023,0x462fe118]) (by decide+kernel)
def stopd7_34:=stops 40 [0xd2bc014195e0075caf,0xc1473bc01e58778013,0x16683bc006aac3bc02,0x77880fd2bc914415e0,0x41d6b2b083bd60410,0xc414195e3ae20af20b,0x80db245405fac2df2f,0xb1b34bf406365f9058,0x2c4bf245d05fb668fe,0x7f5c61fa5fd708feb1,0x7e97e9623fa5887e9,0xbb201fa5d87ed42fc2,0x785f89187e97e1fbe0,0xd8c5810fb58a0bf0fd,0x8e5f98e842fd6045c7,0xbf0960437cb1c7f085,0x5810d1]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 109 1533 [0x493991b9e317cecaab,0xbaabf8531fe6682733,0x6fd267e6f66d36ea9a,0x862d537e7e49f99be4,0xe825c4a93f5cbf4f57,0x9325559bb89dd42add,0xcb5d52aed76f0ab738,0xbe6e4e710cc4b6bad4,0x97791f53714b8b5272,0xa69373724eae20c4a4,0x114e]) (by decide+kernel)
def stopd7_35:=stops 40 [0xf07d905810fb58689f,0x7f5ca3f8eb842dd604,0xfeb0217eb2317cb231,0x3af50b71795857d738,0xc72f882c307dd748fe,0x616ec9617f5d63fac0,0xfac10b2fd608496ec9,0xd67e2fc715617f5da3,0x861ac2debc47faef1f,0x1b2ec82c2c6dacb85b,0x7faf31fc82cd06d903,0xf1fd0c47faf51fc75c,0x23fd7b8feda2b0bf6c,0xfac10d2f9608697eda,0x5833e5]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 82 1527 [0xc183bc0fadd17f8237,0x7f5c6f6fd758c1a1b8,0xf06031d1838d7996b0,0x88c1e0c083b99bb860,0x76e71eae578f5e3d61,0x80e3789bc5c2fd1174,0xfce7f1eb371840d630,0xb3b9f70bf80c220b17,0x818cf337b6c6deba3f,0x66e1]) (by decide+kernel)
def stopd7_36:=stops 40 [0x56a5fac1392febe47f,0x85e8a8842febec7f58,0x544c17a2a350bf1510,0xcbf1512c5e8a8d62f4,0x46bf4bf6d31fc545b4,0x2fc48c544bfaff1fc5,0x4e6cc17b6023f8a8bc,0xe4216f6063f9cd962f,0xf60a4724f91cd42dc8,0x6e1aa4725b91cd8393,0x24258bf6d51fc8e741,0x32caf1210857b6b8fe,0x1213057890d42bc484,0xf1216d52bc486c24af,0xd72bc484b15e24358a,0xd52bc486c2caf1216,0x121]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 101 1553 [0x593b5aaed60e6ee237,0x55ebf5dacb5b932dbe,0x55c48a1555a6449b78,0xf27f5fa4abac1eb25,0x71b6bd7e87df65fa87,0x8bd76255cacd747d25,0x6f85eaab28f8a5f6b7,0xd6a944b635d616ad9c,0x36b27dd6]) (by decide+kernel)
def stopd7_37:=stops 40 [0x57890d8695e243a0af,0xe6b15e4f260af27908,0xb93f61e3f93c962bc9,0x72fac4c7fb111fcd07,0xd8a8fe2f21ee57c60f,0xee5b86387b97d62e3f,0xfb191fc3dc424b7641,0x30c3dcb7b1d1fec6c7,0x7b97d63e3fdc0f72dc,0xd908fe33e1ee5f8868,0x217e0047caf11f0c5f,0x11f2c5e88fd62f447c,0xf11f1532dc47c54cbf,0x47d74cb71531dc54c7,0xf1bc47cc7cafb231fc,0x4047cbb31]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 122 1571 [0x9e426d64e276b35c51,0x5bb2f14c24d490eb74,0x92c989d3ac965d97c7,0xa2adb898d1346a9a2e,0xf12472c9d6ac63ae59,0xac75fa5d36aa8a552a,0xc315277973fef4ba5,0x5895d96a4181882bd4,0x8a05d2b65566922f89,0xc8a8954ab29b642501,0x4d8ed441289571b656,0x4c24d25]) (by decide+kernel)
def stopd7_38:=stops 40 [0xf405f8032f2bec947f,0xbcf04316e65e58bd32,0x86e47dbee45f803c12,0xa60dc8df0a3e45d851,0xff2bc206e47ba6e44f,0x2723bc020e477000,0x7580adc8ef009391de,0x23bc800e47580e4116,0xb9f22ecb7f917e00f7,0x3f8e5842fc820e46d8,0xb181391f6a3917e396,0x2344f84e468df19c8b,0xfee45faea8ff64e3ff,0x92791776523fe2e45d,0x217a4391636ee722dc,0x1e8982f4f44]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 119 198 [0xe3140e8c745aced832,0xecd42cf8c523863b39,0x8f0d7fcffaaebf3718,0x71747d61fdf734de51,0x18fc18f818f4cb917f,0x3151e1908190419002,0x9f3c64506443c32184,0xee2c63d09e59fdcde5,0xb6213dc4f73aec6463,0x6c82f0c900c8e0c7a0,0x2d8c8e0c7c0c786ae1,0x945b191c18fc744649,0x464806401d18b870c,0xcdc6411d54df5f8c94,0x8eb86441ce8c862baf,0x1f463135ffa1d7e322,0x7b96]) (by decide+kernel)
def stopd7_39:=stops 40 [0xe2fcb24c17a40f44bf,0x24274bf205925f964e,0x217f6563f9e9da2ecb,0x4618bf3d30a12ecf4c,0x317e98313ea8313e1,0x92bf306b95e10316e7,0x15f98b17e8363fe60a,0xff9af15f9b715f9a2,0xafcc13a57e60852bcf,0xf9ba15f98e15f983a4,0xf98c15f98215f9ad15,0xac57e641b2bf32b195,0x5f984ccaf097cc57e6,0x60a72bf305095f98b1,0x199594afcd65a57e]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 125 1611 [0xeab3771bbad749d77d,0x68ea96ae74d7737f43,0x36b7885e12ffec3c35,0xd57afa0699637c64ae,0x85f03508f85f8cb1d7,0xc958966ecb5ccb60c,0x1c8596606a9e0cbef6,0x6b0aabd5d8b972548,0xe6a83db3035ce4f85e,0x6194762e61901b0585,0x3dbc6f8ec556512977,0x6f0368fba]) (by decide+kernel)
def stopd7_40:=stops 40 [0xbc15e43315f98324af,0x6a95f98f15f99c15f9,0xfcd65e57e60912bf30,0x982bc210295f9959ca,0xc40a58afac40a57902,0x1bd3104e3f8456617,0xf8bdcc2facc47f2131,0x998ff306849f175984,0x60af0a59857b0985bd,0xe3f856cc2facd47f99,0x617632617ea2617d66,0xd13f0a613f31717632,0xbeb391fc466617d30,0xd1fd94c2decec7fa53,0x21730beb3]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 96 219 [0xf3d7d8e3f0cc813ca3,0xe5c6660665238fd8e5,0xa419a0199c17ca3e17,0x2884fd63358119a819,0xaddadb562329832903,0x23368ac66c15b632a0,0x2b86f46562d65466e2,0x8ce03bd5798cde3823,0x105ebd4dc667065815,0x159b8cb47a32c8ac67,0xb0c9a7a2ff4668065b,0xb563634b32b6e2aab]) (by decide+kernel)
def stopd7_41:=stops 40 [0x6823fd9f8fe67b30bf,0x8a61778a617ffa617d,0x46cbeb431fe60d1977,0xc7f197985f5a28ff30,0x4f970cc2fae4c2ded1,0xda48ff3055c9f10598,0xbcc2dc38e617d6963f,0xfe2b7309f191984f99,0x8ff33617d69a3fab48,0xe1cb30be23f985f5a7,0x224bb0cd985dda88f,0xac7f984165f5a98ff3,0xbf33b985b86dcc2f95,0xeff478b7f540bff490,0xf470]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 60 1628 [0xc6721c560d9dec79ee,0xc218946690ac3398ec,0x8cc60cc43a1e33504a,0xf549eeba6f0374fff8,0xc91c8bfafa33205724,0xfcb037c17dd8d8d690,0xc33a0657f14e22]) (by decide+kernel)
def stopd7_42:=stops 40 [0x2bc07a087380f5d0ef,0xf490ef004be57802a7,0x7802fd2bc07aa07780,0x2bc07a3c7380f41167,0x3882bfd041073800e5,0xefe826cbf104be5795,0xed547ff4c0b7f47021,0x6ae3ffa0ad2ffd582b,0x79fa1810f3f43021ef,0xa086b84b592dfd045c,0xc212f96fe821a35e17,0xf6d747fb5b1ffd322d,0x5f4bd17de85e9c17d2,0xb5f17d2f45f6717ad0,0xdb6317d2f45f6d84bd,0x25e9c1d92f45f6d94b,0x683b]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 70 1653 [0xbfe5dd980e200e1032,0x53072e4e6e60719e0d,0x3a88940e600e500e41,0x2f193f9924de203ac0,0x8d2e4e68a4de760761,0x5abf57cd6f534fa671,0x892622cb882750918b,0x4530a4]) (by decide+kernel)
def stopd7_43:=stops 40 [0xfb691d92f6d9c764bd,0x6b1fcc87a15e64270a,0x1fc6b6c15ec06b4b7b,0x3fb21ad2dedbc7fb6d,0xec6cc317ea0317d6e2,0x6189f5dd0c5d8d9862,0x930d12f577c313f6e,0xf1170d12fc28c344bf,0xd12fd506893ea8344b,0x18344fe4c1a24fa60,0xfaa0932fc28c24cbf4,0x31de126989f541264,0x63f824c23431fc1262,0x63d4e049863f424d00,0x12657dba862fc24c20,0xf4e04997a12620af00,0x93085b849f42]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 160 1663 [0x4c5d11a0c1a041a082,0x1a6234206b63418094,0x4685036f4d6e246989,0xd1a1cf559b8d0c3b57,0x26bd46880dd58d0c39,0x86fe843e8d145958d1,0x43834283461e84c345,0xa181a38f0d1a1bb8c3,0xf0d1e63d50eae1a2c1,0x1a48d4691069015bbd,0x1a581a54371a501a4c,0x8fd7ad868a06880dfd,0xa8f1a60b26cffa34b9,0x92dafa076964dc107f,0x69c069b069a0698069,0x4c92fe7ec34e8107b8,0xc478d3c0d3001dc2a3,0xb5469b351a5c7431a7,0x3bc57ab9ae4234f9ea,0xc02b2f0f54ed6d830,0xbaebdb0d4027a8]) (by decide+kernel)
def stopd7_44:=stops 40 [0x82f424ea16e12610bd,0x12738bd681265e8499,0xc5f88c862f8804997e,0xac4313e3d2189f5e10,0x7e1461ce5fbe0e72f4,0x1ce4faa0e727d50739,0x146f8bf401839cfe4c,0x3e27d53e2fc45df17e,0x862fd33e27d33e2fd5,0xebce18af27b0c57af1,0xfe08d7c18fe7c2031d,0x63d4e3e0c7ebe4018,0x5f807c5793d8de11f,0xbf0b17c5fbe1057be1,0xbd7c60bd38f8bd7c80,0x88f8bf68f8]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 206 1697 [0xe5995cbf4c1fa1b17d,0xc1f750fa6ee2f43e87,0x7360497cfba86c2cdd,0xd3f7e90ea9fd5a66e5,0x5c975e492b040c77aa,0x2ba59ebf608b8131b9,0xbc83ec645e793b773e,0x806200f00b677be22b,0x6bb9b907d748a52b24,0xa637eb92f97117bfcb,0x913e9225d3e98f9f9f,0x277918a647fcc69e4d,0x9f55a27d26727b2449,0x333a0909be496cab31,0xf77e887f74a3478f3f,0x79bc6b14bd52728e72,0xf1ea536ea5ea9bfe25,0x480f309d14aa7d77cb,0xf4be22ea45019c24aa,0x29f9665378362]) (by decide+kernel)
def stopd7_45:=stops 40 [0x1f17e192f8bf7db8bf,0x5f17ef9c17efbc17e4,0xd2e10c5f3e09d2fc21,0x8627d7a4317a72618b,0x28d2ccbbb790c4fdbb,0xfaa0a30c6fa64b327c,0x8ef0a34c4f851a60c6,0x8fb0a31018ef001461,0x4bf0a30d68fb381461,0xaa1ee1461031ee1915,0x62bc28c73431de1461,0xfcaf0a30c5fe778e68,0x851882bc005195e18b,0x1842fd1547f0a3b45d,0xc28c284bb0a3305f85,0x8627cbfc6f0a30812e,0x45ca0cbbb7d0c4fdbd,0]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 160 1754 [0xe4efdf5ba5cf73a5cf,0xfd3cf748dddfefa4a5,0x97a5f7d893a4574a3c,0x56524fa1363fa1d43e,0xd1bab2566e6944fae2,0x98ca0fad5abe914257,0xee919b194028c69568,0x1fdbd9f55d1f249566,0xf29e3cab377599f564,0xbb8ea8123092c98ff1,0xd66149bbac63772b04,0x1c4d570fe2cd9f03e0,0xeb5d24b8a1d5e46fe7,0x9d8dafd564ef239bea,0x37777a1f6ce34fffa3,0x313ad8]) (by decide+kernel)
def stopd7_46:=stops 40 [0x3e9845c31be98a0c9f,0x70c77af2862fd308b9,0x70c7b9c1170c7d8011,0x8a218bd0e50c5f0411,0xc5daf7862ed7b4317a,0xdfc313e36e18b75f10,0x3e2ca96a57dc08627e,0x54c5faa16527d325a9,0x2ca8031fc2ca989f16,0x5f8b2882bc35c197e,0x78b2962fee147f1654,0x8316e71218bf165bc5,0x579c58627cc2c313e7,0x952fd504a93e96e12a,0x18254fe4c12a4fa60,0xa18254ef8818254ef4,0x1012a57a1e8fe10]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 110 1781 [0x94a82d7a41d4dcdafd,0x3acdcb8d3ae656d4ec,0x2f75f4124013332ac5,0x9646f421f6c562f4bd,0x94d68d8926944aa4ad,0x7766f495d95e63771b,0xe7e87d2565f4b3f2b3,0x4d3efb09d7d083abe7,0x4d252fadaee6fecbba,0xf57d8a5e3148273248,0xdfcd4]) (by decide+kernel)
def stopd7_47:=stops 40 [0x5f85484a95e80254bf,0x84a95f10254af2c12a,0xf70e18bf4c96e4f842,0xc6faa6d927ca14316,0xca80063bd52627d526,0xde548031bea823431b,0x1637d5040c7baa4018,0x888862bc30ae97ea83,0xc67aa0018cf0c8b257,0x3831bca870637d5080,0xd5040c6baa3818df54,0x9ea830ae9bea835435,0x3ea8322c99ea844431,0x3ea8411ea8011ea801,0x3eaaa12ea8212ea821,0x6eaa713ea9a13ea8c1,0x12e431]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 183 1801 [0x94a812733a7f2e5e97,0x7a1b04c51ca3409411,0x5f482529d02522b209,0x241e5973ef24ec9124,0x12a1d3ae7c83ca1079,0x84921cd95645f4d824,0x22a8532fd2aed39f7a,0xf502584a7536ff4653,0x6e7c4c7684d8c09772,0x583c2bff4fcf920a8a,0x7e6cf6c903444d0a5,0x96aed1920e8a098041,0x195677b7e8cfa0f56a,0x66c0ff4a2904b4f752,0x3252ba7242d0260077,0x6ff467de484a23a853,0x61494c740988472573,0x31703f8079fcd88e6c,0xe13881e2e58c5ec5d6,0x54abb7aeb5e820001f,0x1013d8792b2dbe1e29,0xc4687ba40620]) (by decide+kernel)
def stopd7_48:=stops 40 [0x8ef009831de99b6c9f,0xc5f858a60c6fa6101,0x89831ee8ae18bf323,0xf904c18df0974c18df,0x37d30609d37d306f06,0x319e0130633c4e5306,0xc18df3234c18df4c20,0x7ccdf4c1ae24df4574,0x6b46f9c4c18df4c19,0xf4c1aa1ae1130635d3,0x627d306dc6fc44c18d,0x823d30827c02623c02,0x4f9c4c4f874a627d30,0x4f844c4fa6b44fa6e8,0xf68989f0d74c4fa630,0x85313e982a49f4d389,0x260a727c2]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 147 1803 [0x7143217bcb8e1a7a41,0x84132070f02ed71e38,0x6e11cb82d908e5a4fc,0x66c2e3868397949d6,0x5020a1fcccc9a5cae5,0x893f32f2387039808d,0xd66e1d4b64a64dc239,0xd49e4de566d2399149,0xb211cd45639a011ccc,0xc098967de7e1e38787,0x473607302c1e7fd04c,0x39c9ce39c06b0e6e22,0xce0e7c1060deee39d0,0xad5639e039d92f6e71,0xad3f9fe71ce030e701,0x1cfcaffb0e7c6a39e8,0x307422d1d0408e806b,0xdc7440239e9637f474,0x70c6e1b0e8c5dc7450,0x49159bdb6e7c748074,0x5daed3047]) (by decide+kernel)
def stopd7_49:=stops 40 [0x4093e156989f88989f,0xc27ef2627d36e27d30,0x8031fc004063b933,0x2fc006dc77808818ef,0x3a77800850c778608b,0x4018ee004ea57800c1,0xe0035a3bc01c0c7780,0xc77800d50e7001031c,0x863bc0062c7784b800,0x863bc00608b3bc0067,0x1bc1de400063bc0064,0xc01e0c73800ce0ef00,0xde032063bc00614739,0x639c434415e00305c9,0x63b86dc40639cc0440,0xdd0ef382031de8040,0xe2035439c2080c7388,0xac2031d]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 158 1866 [0x6d2b173f31b9ad2392,0x86464a66d137a1b496,0x258cdc9679f1f24f39,0x65d517766cbdb9cb23,0xb196b991b4528a49f6,0x5fab0d5cf9764ac9da,0x6c9076264820e59ae4,0xb39a245ddcb93b2cbb,0x5892d79e3459fb9a48,0x6cf731bbcfd2fce576,0x65e3977b9cec6244f2,0x57c48679cae7597249,0x21618810a0c6042487,0xa6f93b457b9394e350,0x8790d6e495fdfcca96,0x64524aef4086808606,0xa922cbc10e2cf73a8]) (by decide+kernel)
def stopd7_50:=stops 40 [0x8f613f0c5f080c58ef,0x4bf0b10818f70811a1,0xb9862fc454317e183c,0x7c4100637c2200c7b8,0x31fc110063d845431,0x8200c6f200d38fe688,0xbd862fdb747fb8b1fc,0x93e2ea189f17b0c5f0,0xe4123f9c2092fc30d0,0x9a3f9c14d2fc534317,0xee702063dc304d97e2,0xf07d903818fb381aa1,0xec0316e718063dce06,0xaf3814a18ef381be1e,0xd60af381ac1de14a18,0x5a18bfb8f1fee347f0,1]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 208 1905 [0x286ee4aea34e952f72,0x797a1044c08a4930f2,0xde09045055cea50757,0x4a4cc383ea08a8197d,0x4cb85408b01f4a1e1e,0x165de8f49927eb2e4a,0x64b5a36e83879b2287,0xd2489e1294a5349072,0x7beda36750fa1b2a75,0xdf559754e69db7a1b1,0x52faed4ce8cebd42ad,0x26a3ad8a3925dd65e,0xa565d68b2d730f665,0xf4959026c5bc52ab8c,0x51babfe96b2306ac49,0x5648ead27571854461,0xb5eb4f2aabb6e30abd,0x7183448ead2752e306,0xf38334fd1c52ae93a9,0xb8c2a27495a9409b94,0x30aac7bd11892ada55,0xabb2a593acd572a9ae,0x23adcdaa65ce8b0]) (by decide+kernel)
def stopd7_51:=stops 40 [0x11fc984317e15a18be,0xc5b8d2862fdb7c7f26,0x8c0c5f840d68f73310,0xc20c4f865c5d8c0c5d,0xbb3d94040c7b06344f,0x1031e6302063dc2060,0xc2065c79840cb8f718,0x8f7841031af082063d,0x2063d4206346b840c6,0x818b1ee12e1031ef58,0xde2040c7b840c58f50,0x1ee1921031ee1036e3,0x6707b840de0f720103,0x609d3dc2142063dc20,0xf1db0c5fdc8862dc20,0xbea418bf4bb1fee4c7,0xa418]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 192 1944 [0xc112755e3c84ace77d,0xfa535583ec1cdb1409,0xcdc5eae74f8a04e4a4,0xab273a7bd7aad1f557,0x6ae6cac95fd7ad5c9b,0xe875b5dcdfd07879ff,0xfb7d1d104bffa122ff,0x6f565ef494aca0a116,0x828814929320a19df3,0x20a29ef9cf4f4a9244,0xf4aa33a828c07c8a9b,0x4924814721fef59412,0x94d2e9052087aa121,0x6920a4802a1ef5f4a9,0x2409e01899b161fec2,0x5a2286efa04f487848,0x9919b792f9319276bb,0x5544c81540ad3c927,0x719055c2d49e0ab16f,0x82b202b07a45f5125,0x43f415b13f4a505682,0xbd66c1f6de9bb8eba5,0x2de73ed]) (by decide+kernel)
def stopd7_52:=stops 40 [0x1881cbf5fd1fce847f,0xd72e3fdca8fec8316e,0x9c7799e862fc42c317,0x62dee6c7fb991fe206,0xc5fa488febf63f9998,0xc5de20c5ffe0c5f7e0,0x2fdb847f0c3465de20,0x846c317e5563f95586,0x747f3350c5b88d862f,0x317c32e18bfb9f1fee,0xfe1f23f87c862fc65c,0x49218bf0b30c5f9db8,0x189f2018b1bf70316e,0x981862fc30ab93e20a,0x6063f]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 158 1920 [0x53831711ac5a855bbd,0x5c83ab8e654d7a6e55,0xa1b65ab965afae32ad,0xaede7b9d4c7c203636,0x6d60fbd6d3f1f084e2,0x5c13cd99e156e704a6,0x847c3357047af2de8f,0xc1f4362590d87c41de,0x6a753e6bfa057831aa,0x1f47b0035729b3e84c,0xba847b21584cfab582,0x33e87c6223e290e173,0x7b108e52e6bea057c,0x5fa855bbd1f1cf47b3,0xdfd08f906a170f6807,0x507c9023e39a861eac,0x98f5b63fa1d79ff47b,0x1dcebda05a899]) (by decide+kernel)
def stopd7_53:=stops 40 [0x30c5f89e862fee847f,0x618beba51fee8c7f1c,0xf8ad8627c644313e1c,0xfba71fc9447f2510c5,0x862fc8ec317e1fe18b,0xe64a18bf3d50c5fdd4,0xc62c7f18b0c5fa3f8f,0x61072ff6062fb6062f,0x8fe8b618bf3390c5b8,0x2f88fc317f7563fa2d,0x2218bf14b0c5f91f86,0xa4317f75a3f9488fe5,0xbb0cd0c5d91e862fc6,0x7d7623fdd78fe18224,0x156862fc82c31]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 136 1866 [0x5631f28e39d4a3b07d,0x9658d1b6a1f431b1b5,0x940b58e93c863630f,0xe191d30b07d1ed8e7d,0xa87d1f34df95611f30,0xeee0ebe2ad43c21573,0x7c907b7079003572e8,0xf6e5a7a1d8027ebafc,0xf9e02dc0f9c1cc93,0xb60d3502dc0fa00f7,0x8ec204dddd75fa3dd0,0x760fa26b1d8837d43e,0x1ef0d74150fa46cc8f,0xa3de91d0340b7818f5,0x8fa66b1ebceb1d83eb,0x6940502e007565a5a0,0xcc2ce9cb4943df03a,0x47bf074e27fa05c40c,0x939b06d36a1f]) (by decide+kernel)
def stopd7_54:=stops 40 [0x1b618bf6e31fcab47f,0x85f88e862fc36c317c,0xb2cc17a59610bd2cb0,0x31fdb947f2cb6e52fc,0x25bb73982f6ed47fbb,0x7f1060af0820af08dd,0x1c7344f8c1c72eeedc,0x8871cbbbbb1feee47f,0x3bcafb838e5bdde8ff,0x7001b72bc00bf95e00,0x415e012083bc020107,0xef1140af002281de90,0x82bc0082c7780ac20,0xb8007795c032083bcf,0x20ee0020c1dc002083,72]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 130 1793 [0xfa3a791a502e4049d,0x2f05f97a8ea00bfcf6,0x75007d507d4017307,0x5cc8ce87d60f647c0,0x3eb94f1f601f5c1f04,0xb43a9e61f601f6473a,0xb62a68860ba94fa78f,0x87952734389950dd8f,0xc0bb0617871b6c68fb,0xa4faa3daaf5717c61f,0x8d6b750d3f26617aba,0x1f8030fbe0fbc0fba7,0x1c1771d987dc07e113,0xe407e32c3f1168babe,0x87e807e707e607e507,0xb07ea07e90c0e6aa19,0xedb0fc607e57572c7e,0x57c]) (by decide+kernel)
def stopd7_55:=stops 40 [0x3b80561077001140ee,0x820ee007841dc00416,0xe003c4bf0b1485f80c,0x3bc006ba03bc008a97,0x11101de91017e0104e,0x80204ef0ab0080ef0,0xbc800406f8041b8ef0,0x80bf0081e1de02f203,0x26cbf00802e4df3c,0x1816e72817a71217a,0x9e385f8808fe03e16e,0x58fe002b4be0015a5f,0x185d80505f50e85eb7,0xd13f08013e43a3f80,0x7808810ef0010b1fa0,0x408b2fc004dc7]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 150 2020 [0x87ed087ec2d2b4b0d3,0xc0b6c43f7911fb87bf,0x78a71a6aeac305e01f,0xb2fdb11fc83ff1fc45,0x3fa03f999aa2f9876b,0x7f7e78fec662e3fa8,0xd1fe01fdc70fec0fe6,0x6e8ff26bc627154b86,0x1dad993b738ab8ff26,0xe38a3eaaf9a65ff9a7,0xd2dd8cb88ff46b9b95,0xff80ff61bd6971b5b,0xfe663f506f0ffc0ffa,0x100058c18ab746af8f,0x80207eb0dee72004f,0xfb080525c8040dc803,0x900c100453fcc1b807,0xfcc1b90de3fe1abbe7,0x37773c80329]) (by decide+kernel)
def stopd7_56:=stops 40 [0xb80082627380bc10e7,0x2843bd100087b9e085,0x6ed1fc00409d3bc004,0xc5c47f0118be0118bf,0x138fe7aa16e02f5439,0xb8ef0058c1fa6ae3fa,0x60274ef301165f8031,0xbc05df95e00f1caf00,0xe77800d72c7786bd02,0x31cae0018e5780c81a,0x2bda1e2bc010395e00,0x78010929c03229c032,0x9e95e0042cae002165,0x77d09c57801c52bc01,0x9995e0344e3bc0169c,0x3c1525780bc12bc01]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 182 442 [0xbcecc117f6c804225e,0x80101e23ff9997a5c,0x80808807080631c805,0x70db2024e72000b7c,0x80c080b2321ff42028,0xbb101c101a100e6aec,0xbb7bcf4fc642f8ffc3,0xede2040f064079197b,0xc55c6c40804078eece,0x23b9e9f3c5ab1758d6,0x76099cf46c6d93b102,0xac4812230a7409f0b4,0x9bdfbab1e71b2a634c,0xe091aa2f335a5e3779,0x6ac79d85ab6cc26780,0x79993f47e134007087,0x634b0d316a9a2fb639,0x57335a3cfcd3b63ce3,0x90282b204c4ec1ce9e,0x3bb2b6f1be56d8]) (by decide+kernel)
def stopd7_57:=stops 40 [0x2fc024dc77808890ef,0x3a77800854877a408b,0x481725fe4485f80481,0xe5242fc9347f0090af,0x485fa40812be2242b,0x4d05fa2485fa4705f9,0x77d008b2fc050dc77a,0xc7fa01725f80a013a,0x502fe5502fc0502bc6,0x502fe83c2bef502bc8,0x622ec07e2f807e2fd1,0xc77808958ef4671fc0,0xe4ae3f8011b2fc056d,0xde3f801972f800cb97,0xc32dc005997ed]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 168 454 [0x23271479eae49f3f32,0x9f8818081708160815,0x881a39e2ae40c91da4,0xd527b674726f85f197,0x75c40d96d42adde8bc,0xc51aa9fabc55f32070,0x207c5640f1e2074206,0xcc8211d0fddc41002f,0xf90440bd5fd157207c,0x1291572090208c0c76,0x3a3f27ef73d5d3f3a4,0x279fa866c1ea41301f,0x6772d689404b57df77,0x1904c673f21b104e78,0x4b33e23ee899050783,0x3ef1ee720ac20a820a,0x7ce78d9cee7b663f68,0x6f20acfbf3f320a81f,0x5ed88b9dfd18d38e6,0x5be40989c47e0]) (by decide+kernel)
def stopd7_58:=stops 40 [0xce8fe00674bf0170b7,0xc016dc77855802c778,0xef0178b1de4001637,0x1002c6f9e2c5f802cf,0x8b7004d65f800b52fd,0x579e0a72dc5247f947,0x25195e01bc4af00386,0xbc01e8877805792bc0,0xe32bc8055803acf442,0xe0064caf001c657000,0x47803372bc015f95,0x409d60056c8f191,0x578023b2bcf04095e4,0x30995e00cacaf0097a,0xfcf04597e00f6e3bc0,0x8b2bdbd47f6f31]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 182 2030 [0xf9cb9d53720b0b1193,0x682fd0fcfaba3c9e74,0xfbf3c82f15e6417041,0x24180e20bc20b420b0,0xb906205517545c8040,0x8f105c0559064100a4,0x7504c834224199120c,0x3aa479fecc83331ea0,0x641a9ae7676ee78ed0,0xd60c83708362302147,0x3766f0758fba3ebe36,0xd83aa9f2ac7281d73,0x1ba07608dd900c53f2,0xfea18d20bc1fcccf,0x883a0d3107203b2107,0x441e0690760b8903a5,0x57c2b12078b03b2633,0x6d85cd8c503b45ac18,0x7a1bcf6362f40ed82e,0x1dc39e320ec20e0890,0xf030b207c1fd8c5a8,0xcf107c6bf720f47762,0xbb890805bef634320f,0xdbc687db79ee2100e7,0x6f05f4fba3]) (by decide+kernel)
def stopd7_59:=stops 40 [0x41cbf01b0be01b0bf,0xf4af00382578e98fe0,0x325e3bc05e195e00a,0xe578010d2b8008695e,0xf995e008acaf0033,0xcaf0044e57002272bc,0x1f52bc037c95e01bd,0x95e00dfcaf0055e578,0x9d3bc00429e3bc05e2,0xfc01e2bf21e2fc01e0,0xf37d97e4de78bf4531,0x3c579e0912dd11e2dc,0x7c00717e783d4af085,0x872fc005797a0071,0x392fc20c7f0010e5e8,0x4625f801]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 197 2080 [0xe6420914cb34f5fe71,0xd1b68b42e7773aa739,0x4fc0558d0c84308423,0x84409d5b1a6e895aaa,0x817f09d547367e978c,0x23042286f4b8393f9f,0x231cbdb3978e60f084,0xef00c00185b2781a8,0x60ef96078497cd5b66,0x4e47c0c11a1503c46,0x1f0616f17ffe8908e1,0xb03ca473e7e8340f21,0x39a0f31e0c8480cabb,0x1909410924b9a6b4b9,0x99ad18c84c084b3577,0x40a07a0978e768c72f,0x20c8b7c84e084d358f,0xd25a3e890a06a4279e,0xa419c90a223559fd03,0x43471b3b33b890a610,0x2808220c64d1a61213,0x508a61213cf0484e08,0x5232f94c824232f921,0xbb74b663cf681eb085,0x10ac453e78]) (by decide+kernel)
def stopd7_60:=stops 40 [0x3525795b8fe00adcbf,0xac037e95e47a00af00,0xf3caf0011255866802,0x70020b2bc02bd95e00,0x9f95e00f5caf004165,0xf0097e57803bf2bc01,0xc32bc008e95e0036ca,0xe0186caf0094e57802,0xfe57804c12b8026095,0xc00fb95e01c04af00d,0x64bf08f005d8033b2b,0x121de1620021de009,0x800f12bc013f95e162,0xef00e0657858807067,0x219e012e4af0b10078,0x2df2bc008a95e16203,0x2e65780]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 182 2129 [0x9a946519aed575ddb1,0x5adba81ec2c68642b,0x40f686ca737b98f935,0xa284c6f331b28256db,0x17c1ee35478fc6d949,0x68bd3f9fad1727367e,0x991b6713660f7842c1,0x3de0bdb30c2fd3c0d,0x37c81d0be0c296b73b,0x1647798b9db2b9d1f5,0x90b67885a158bccbb2,0xc66d85ec6ed7402e81,0x7c00c3033d1217084,0x78f3c7369adcfcf6aa,0xca6e997f4bacc1cf3c,0xf1e8c187085d39d5b9,0xb1b9f83e7062017e42,0x4548602242f9abb0d5,0x924861238c85e2d062,0x2a0c18a08610862238,0x18bab1218c47d554d0,0x7d7ca8be64f062cb66,0x234]) (by decide+kernel)
def stopd7_61:=stops 40 [0xde003a501de00a14af,0x4077800880ef0083a1,0xa03bc0201373bc024,0x7a03bc0200a73bc005,0x1b93bc44c0203bc006,0x2033c02008b3bc020,0x80254ef007901de40,0xc005ecaf00802e4cf0,0x49f2bc0742bc00bd95,0x1e2ea008f0178e5780,0xb2bc01c0e93ac00d09,0xe043bc01ce8758009,0x6803890ef0072a1de0,0xe1d600e503b401c487,0x38758039d8eb0128,0x7007181de00e783ac8,0x60538060578038c0e,0x1cf8778]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 205 2148 [0x93b97f17c2e5373e76,0xfff895172a2d40c601,0x9aa2f98b95a2f6eff9,0x6e652e5e322e2ea91b,0x19d13c1900d17fb9a4,0x6a5dd9024d2a8ba3b5,0x407cfdce2e46971747,0xd83d4d91daa7c5f064,0xdede36d60c0c63ee46,0x82f63485edbad03e47,0xbab114d88db6eb40f9,0x4ef5563cc1f40ac696,0x50d247b6f7459978bc,0xcf7ea22dbdcfdee81f,0xb0599b18ca1f9eaf29,0x2638c805e33f6ff40f,0x602f002f11f39665a9,0xc6ec539a6acaac7994,0x1f38bb245ba73358aa,0x9d85ab6cdc3503ee2b,0xac9d405e09528dd25]) (by decide+kernel)
def stopd7_62:=stops 40 [0x825780f8538039f0e7,0xc008095e70404af006,0x8bb8de705dcaf1011b,0xe77803c70ef0179257,0xa57800ade877003828,0xc17a1dc002b4ae0015,0x2bc026195e00e15e01,0x1bacaf017965780343,0x68049d0ed016ba1d60,0x295e03a683bc050e87,0x84a57803312bc00d,0x3ac024b477800968ef,0xd68ef2002d1d60255a,0xb80280877005057803,0x43bc0040bb3b80282,0xb0030af003021d6006,0x30a]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 297 2182 [0x891089023223c20178,0xc88f3394f0540fc0ec,0x4022342c735489222a,0xa4c55f3e0e81f91522,0x3f411281126468fa8b,0xaa98d4294ae6e7c150,0x9c644b044a989219a4,0x54891088e095912e66,0x9d95370540fd818d91,0x7332260d5dab1a2553,0x24c7644c9ae7095489,0xbb429560c894335712,0x644d04ea9a8e8f31c,0x788c89d0d2270226cb,0xae7603182280227c22,0x4508ac489733764479,0xcaabb7ee78c5dd3986,0xc5336961abc76cc337,0x644f8af9c489e089a3,0xa07f436ca9a4501eb6,0x4511e9fba3eb13781,0x1001983fe6645180ff,0x8764529f72290f7014,0x555275e03a02290229,0xca939b9cbd0e5664d2,0x22a822a422a0229c0f,0xff22b822b422b022ac,0x181d011621160115e0,0x11661164588a20967c,0x8b708b60c6916a1168,0x8bb08ba08b908b82dc,0x8bf08be08bd08bc0,0x8c207ff9bfc8c108c,0xc548c608c508c408c3,0x308229c23242320231,0x8cc08cb23232808402,0x844f11861150788cd0,0x40233c23388cd23280,0x234c23482330234423,0x788d4249acf7fa080c,0x4479191aa00bc1146,0x7edfa820401922246b,0x9066327e8b1a311ae6,0x354017822360b11467,0x2370236c236823642]) (by decide+kernel)
def stopd7_63:=stops 40 [0x2ac0045c758008b8ef,0xe00c15e0021839c02e,0x8778021d2bc00f095,0xf08011f0800433e100,0x447800868cf0010d1d,0x560876800cb0873803,0x2163bc25c0043bc0,0x70014210e70010b1da,0x77800cf08778009d8e,0x77800c908778008116,0x1c1de002783bc80008,0x828e73803c10e7001,0x409139d100087380,0xe00205c9de032043bc,0x1677807072bc013995,0x2315e01bb4af001961,0x3495e00215e02315c0,1]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 343 2217 [0x282374d48ca02120b3,0x6f01099e231024f923,0xa47104708470046f84,0x3bfbda064dcf5040a1,0x4f06684282aadffd5f,0x2390e717348e333085,0x80858f13ab98662394,0x39cd63085c23142239,0x88c6085fcb91d07952,0x473846f04671184307,0x8064c17e47484741ce,0xa88c5ec2f1fb9fa081,0x4322a5abb9723ac23,0xce11d811ce11be119e,0x68f118e111d84b8b91,0x238023742340232c08,0xaadeba0a081ce723b4,0xe11dc4bf8c3aa79a6d,0x4789e23c00820f11d,0x8c20a08b205ed2e479,0xfa082c22ccd5d8bf97,0x47a04799e545c8d839,0x108d1156a23202772e,0x608f608f505c8e808e,0x8f808f705fd906422,0x6a84660113842fc8f9,0x14045c12e476847484,0x3e791f411dc11c8661,0x79f7cc2290de45c8ef,0x2ecd5dc6115045d047,0xe1cf991f66a11584f2,0xf8762fc8fd3c47a847,0x3c6116045e1623fc23,0x97a7f308b422f4d5df,0x1b6661171e22f82400,0xe47d02c8f608ea2389,0x1179e22fc766240417,0x19214b91d60391b866,0x95d0d0460041803281,0xe208d3090309021ddf,0xce47602fc8e608e508,0x5059200120811e62b,0x89676af9c907090609,0x97fbc6119046012e11,0x8284809abb24242420,0xbe4608eec485848504,0x95b0bff73d3f184660,0xa9781ea795cdddad9d,0x7890c15779eb2eeeb9,0xeec90e090d25e181ea,0xdbfc910090f3ce332,0x8b97e717357e731ffe,0xef3e82823705f]) (by decide+kernel)
def stopd7_64:=stops 40 [0x2e237801712bc40c6f,0xf0014350e70062a1ce,0x73803d50e70011750e,0x6caf002325780a8122,0x803572bc021395e007,0x9de00b183b40563076,0xe4ef2000c1de00c045,0x2487700a490ef00602,0x22d2bc0116a43bc05,0xf0049a578048b06778,0x64ef5850090ef4940a,0x121de2b290af0090d,0x9490ef0090b1de12e,0xc0067a43bc024ec778,0x2cef4837257867a42b,0x90ef0019290ef00902,0x12383bc024f0779000,0x440121de0]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 214 247 [0x2f697cc5120c09005e,0x3d2ea922267677e8c7,0x7e4144c26282380195,0x8916f10f64b8eb43b1,0xc9142c47816244c764,0x30f589110de48799f3,0xcee8eee38db3244024,0xc8aab8d5312265a5e5,0x22a585ab9847458c11,0x91639c23e33e7cb8b9,0xe7b123058917023f0,0x17fa1d5fc0cb02f090,0xcb048d0133962464,0x28a048c8ae43f80bd,0x90c21f8246ccfc125,0x23eb19238795f31450,0x35573b7824b239912e,0x910099cf4491d024c,0x345891e15f049a3bf6,0x2848f960738f049c12,0x809f0b124246490012,0x184911ecc25919f091,0x1c025a09253c492049,0x43f1157cc25b088009,0xe848e8472048d844b8,0xcf37c4938ac9263c40,0x13e30974cd5c25c0df,0x2527b9f324a01784bc,0x24b0f12561254124e1,0x40784c0125a7a3097c,0xf3dce472849702f098,0x9310930092]) (by decide+kernel)
def stopd7_65:=stops 40 [0x3bc06448778049a0ef,0x3c5780bcd2bc0240b9,0xc00ea94e00754af159,0xec8f25500478037929,0x803952bc021495e00d,0xaf00584dcefa026e57,0x3b80681373bc33c4dc,0x65780bcf2bc050161,0xa011677809540ef003,0x2bcf502bc800a07780,0xb93bd100a077d0095,0x2bc07e2b807e2bc050,0x7801a32ac0622ac062,0x2b19e0119caf007925,0x459de0033eb1de12e0,0x8d95e02b05c99e02b0,0x7092bc25c03833c00,0]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 232 2354 [0xb1da131814e81311e2,0xf335bee13202ff8b9c,0x1cf23545e66b14bc6e,0x3cec2d588622185150,0x1d123f0a2c03a03b56,0xf1cbd85ab1a7985170,0x523630a3003a44413c,0xb335a3afcfcc519026,0x932f90998b18cfa354,0x1ab6c485319628d0ac,0x7838e5876099cf2ab4,0x1e67f52e71717984d0,0xd993c26d0dfe2e6136,0x26f019725ddd8826e3,0x5ebc4492f2ac7ab1a8,0x8907e613800cc12f64,0x7205ff10a482713dce,0x3f2b1d5a5efcad1a82,0x6667e7c1973ea8e6e7,0xfe4597351aae7b4b95,0x72f617e2c06b3146c9,0x5aaad2e598a3804ea4,0xa04ec1a51f392b754f,0xed9fb9cdcf9d95b0a3,0x7cf9f9ba7c4295aeb9,0xa7354d27c2f99bd93f,0x238defa17b0]) (by decide+kernel)
def stopd7_66:=stops 40 [0x9701a0cf0970078ef,0x72bc012b95e00cd4af,0x1314af0032e570019,0x667806ef2bc038595e,0x65780c826667802c26,0x6194e00924af0016,0x19d2bc05c29c05c2bc,0x9802c77802c14e7780,0x8002c67802c1167788,0xe00b04a9de00f163bc,0xf95e00b84af4400b19,0x14e57802bb2bc00d,0x723c414011e02f44af,0x994af0016a578015,0x95e0251e39c013595e,0x2bc5bc6f1491bc00a4,0x4da5780189]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 230 2380 [0xa3c04ee0bd8a24ee32,0xed1824528fac7e88b8,0x9b462e2e518bda30c5,0x320ede79d6fab026c8,0x632bf2ec51f027939e,0x13d052fcf9db9c8a,0xce0997b2ab3553cc29,0xa974a148409ece7217,0xe6a8b97dce8fae7159,0x9fbe7cf29650ead926,0x52e09c991734b2512e,0x7d5daa2e517c999776,0x9148809f454c265e39,0x67d585231531a4bed3,0x1541f7b1b61490b064,0x41736d2f3a322e2928,0xb47d59ff1b614980aa,0x652e8f9b3e0ce04eab,0xc1598554033a065e27,0xaac54a22e5f3e717b1,0x7c5fd1a73149c0ab40,0xcec52802ae238f3d46,0x67c8ff1bb4f9ce067,0x9cbbbcfada14a40abc,0x4a83056003407a2577,0xcbcb83db3970727f31,0x5624ee0642b11d]) (by decide+kernel)
def stopd7_67:=stops 40 [0x72bc017495e00e0caf,0x1c3caf00e1a578030,0xe7380bd52bc05e995e,0xaf0014e28e73803c14,0xbd92bc05eb95e018e4,0x3c19e57803c19e7780,0x578041d2bc33c254af,0xe0eb2022600eb00862,0x341de01b3caf11301,0x8022f2b4011795e226,0xa94e00accad0056657,0x62253803112bc021,0x93ace14011e86e008f,0xde6579e1b92bc8001b,0xbc037a95e02f6caf00,0x8008b1473bc01e08b3,0x117a0ef001aa11677,0xf54af0]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 197 2407 [0xa295815996342b2032,0xe0cb60684fbf9deec9,0xec63471ced627e3ced,0xac1a694519a74ecb5c,0xc2b6ea14b00ad4cddd,0x3277cb2443d0260dad,0x203f1b98a5a056c146,0x179aa4f6cd5c2b701a,0x46297815d0a8570583,0xa60057647ce457280d,0xbc151491b9c6ae66b0,0x5632b360c1d9053202,0x5f0469465e6c614c82,0x614cc2b0a66057a061,0x730a68057e44db20d4,0x5a14d40b00b45d9b69,0xb0b9853602c1226d90,0xb9cdb1853702c205cd,0x2c339e334a7549ed44,0x939a30b9d941685380,0x26f48fafdd304bb24d,0xfcfb7dedcfd73536af,0xf9f3d59a6e6ef9fee2,0x2357e]) (by decide+kernel)
def stopd7_68:=stops 40 [0xb2bc038895e00c94af,0x78324ef0087257803c,0xb4af01b0ae01b0af00,0x4001e3bc008395e005,0x19e00ce4af2003419e,0x11f95e0074caf20032,0xaf00582578014b2bc0,0xf783bc01c395e01294,0x7807152bc038995e00,0x7595e00f34af00e2e5,0x4401c19e00f383bc01,0x5e0114caf00e02e4cf,0xf2bc01379e3bc00d89,0x3c77803d7ba778026,0x3c73803cdf677b208,0x321e3bc01e09139d10,0xf05c9df90f15e0]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 242 2422 [0x53ee8faf8db5832d63,0x9d1f5549fe8c53902c,0xf4fe7dfd034613c5c,0x72e6416504528bc2d4,0x2f1160e6b673e483a1,0xf3166db9c2c601a403,0xd41638a94750b280c9,0x8589632e7cd122f190,0xc4673cff19429d8165,0x492cfdf314f00b3036,0x14f40b349744839be9,0xefe61fc8c5138bfdf3,0xe05cd89e8126947d79,0xc95893b2bb922a853,0x6315000b38b58d14fc,0x4fc62956eca8faabe3,0x54102cf0d358d0cbee,0x405a0472ff7c59cf9c,0x8605a26669491a28a8,0xd50a546bd1b0a880a,0xfc6e854535549dddb3,0x4602d31de69f249f2a,0x73766c7ac3f8eeacc5,0x702d425f58e2eca32d,0xe7b9b5944967458c54,0xb548c65b463f448b,0x7293ca532a3aa97152,0xabb44ca5d9ac947622,0x47ce4f2f]) (by decide+kernel)
def stopd7_69:=stops 40 [0xf2bc020f95e78c5caf,0x10f4af00876578058,0x47803892bc01bb95e,0x204a95e716008f30b0,0xcaf00b2657805912bf,0x92bc00a38489ce02f7,0x1c74af00e36578071,0xc5780be12bc00fc95e,0xad0015e57801c57001,0x872b4004395e002bc,0x7a20190cf003765780,0x57ba1bc20c6f001065,0x26395e00f64af00452,0xaf017c657801fb2bc0,0x2b52bc011895e004e4,0xadcaf003fa5780]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 289 424 [0xb58148616c9e297776,0xd72c0f081cbe6adb30,0x4430b6c15280b68cc2,0x5785b810616f1ebffb,0x2df096e33549e36373,0x2e001ab23cfcc54c0,0x82f18c5ec2f9f854d,0x97f469e6e7e62a7017,0x118a9e05c40bcbc63,0x83212032aeec17184d,0x97359dcb939b985c87,0x3315400b940c9a12d6,0x78ba3bbcfd63789a2,0x40bbb27e316e006b0,0xa409a3099709901d92,0x2ea09a709a609a509,0x4818ee3078bbb8c9a8,0x4cc04c882e49f84970,0x6b40c9ab3c4d504d48,0x58664f8aa433f0b980,0x4d69e25748c5ec693,0x462eee326bc67e4d7,0x3b26642574b1362136,0x4d99176175018b9364,0x3009041d8aa605ce2a,0x192083b26d426d08c9,0x3764c902eaa3aa4db1,0x502ec095e055402eb3,0x97241426a4268c8c55,0x2ed224cd84db84d91e,0x8c9313c4830ec5560,0xaae05dc035e5bf250,0xc04838ee3177718b72,0xe03607a24c984dc84d,0x6c41727f31560305d,0x9bb3c4dd16e797367e,0xed98ab205e24bdb30c,0x5e41378130e73eef38,0x30bcc0c9be158937a0,0x7a9cf98ab405e873db,0x931013f9abe762ad81,0x1df3]) (by decide+kernel)
def stopd7_70:=stops 40 [0x5ec8600af01a02e4cf,0xf0055847802bc05f29,0xbc05f395e00504ab08,0xfcaf00b2e57804212,0x7802592bc05f495e01,0xf595e00e34af00b865,0xf00b3657805992bc05,0x8f2bc022094e00d9ca,0xa3d610bd0071e53803,0xefb47f4151fc7acc17,0xacbf203d65fca1eb2f,0xbf27d305edf78fe887,0x27d2fc813e97f289f4,0x31fdc7c217f7e23fa2,0x85bdfa8fe37a70bfbf,0x37b50b71bd0]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 190 2492 [0xea7b31a62ae017b1e2,0xba05ee461acb5ceaa3,0xe8fac3fb3e70fef98a,0xed54b152e2af017c1c,0xc109c03326fc732a9e,0x8226a5cb4ae756a89,0xe05f21aa9270c41927,0x9fcc644516752bd0ab,0x4f03661b9e3b1cc9dc,0x62f6cc2fa01b2030bf,0x40bf8cc2fb2c0f781e,0xe2043d16342b116158,0x586bcb152a2f1e7764,0xbdb3a7c563005d03,0x18091b295598ac8060,0x43c181018606595886,0x2b381829cfcc566030,0x18312e6b45dc76366,0xda397f469e6e7e62b4,0xbd49c615f3ac627140,0xc63c4e284e39e4fcaa,0x390475dd704caab4c9,0xefbc75edf7424e48e9,0xc20f5a312728d5c6e,0x2360cee4e591]) (by decide+kernel)
def stopd7_71:=stops 40 [0x5fdfb8de97e37a58bf,0x1325bdfd8fe37b7f2,0x325f5fe8fff0264b76,0xb501325f5ff8fe15a1,0x9927e104c93e30264b,0x81327b842c1327e9a0,0x325f6018ff8023fa20,0x64bec071ff0147f8c1,0x7fc091ff104c977f82,0xd94c7f1970992fb02c,0x9bf70264b70c30992d,0xd81a3fad08fe88b04c,0x8264be35d1ff604c97,0x10e1325e85784c97a3,0xf58bd0ef9c57e078fe,0x3bcb17a1d]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 91 2508 [0x6b3b553da571ce2292,0x2ab3f37ff82adc0631,0x9212e7566e2fe37a35,0x6d520c2c2776fc265c,0xed9f3d9d6555bbf47d,0xc30b47fce49e717579,0xbba73749eef3759f0,0x93098e31ba2907861c,0xf5519dbbf33f04eaed,0x13d544]) (by decide+kernel)
def stopd7_72:=stops 40 [0xec770fb1fc3bc3ecb7,0x2bdc847f0ef3a72dc3,0xc5fcb17ae463f877bc,0xa47f7251057b41b72b,0x657897882bc6082ed1,0x2bdc9c7f10689f107b,0x3044af107ba5794388,0xa768c841cec8415ed,0x424a76820424e7642,0x3f8e2882bf04e715e2,0x15f884177f8417e8d6,0xe16620bf7291fd3244,0xf882bcf7c415f70416,0x5e41620af10456578c,0x2fe578833f2bcf5c41,0x1de]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 93 2023 [0x36e2da0c400badb646,0x74c274827442740571,0xee4ea8e9ad95b27502,0xd9ac46f5b235a63625,0xd6cc6237ad353c9d62,0x95f1b76d5d6dc55358,0x9275c77a3e977c51f9,0x54e731ac4ec06fda5c,0x215e4ec91311a3a927,0x6b49da236c431]) (by decide+kernel)
def stopd7_73:=stops 40 [0x43beb083b43bc6dcaf,0x7787d8839c3bc4163b,0x9ce1f620a70fb10578,0x257883a729c3bc41d3,0xc8c415f82a20af10e4,0x5fc4163b6b0bf883b5,0xcf1182e579a6882bc,0xd95f83220af4ad402,0xf101e25793f882bc46,0x882bcb7c415e22a20a,0xa011d0ef28510578b9,0x95e4100833c2201077,0x62026caf2d91bce16c,0x759c0820ef3823a1d,0xc041de40e083ae51c1,0x53b010579c6020e738,0x47c29ce08f873b010]
set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 124 2021 [0xc9dd08c4ee044ed846,0xb6aeb1650628626dd3,0x80277c27782770276c,0xe353c9e10d6dd95b27,0xd93d897b93c613c45b,0xed1eb4c415062a2bc9,0xa6fdba9034993c85a4,0x4f291fabd58b289f9e,0x1515d49141a3bdd5e,0x7e2aa27f3ab4f93cc1,0x10c6c32a4f404f3863,0xeaeb127a8349e91597,0xc9e90dfcedaa6f9bda,0xe6a9be6a793d410cab,0xfb6432a93f37c9e72d,0xd813d65b575223cb74,0xec9e82d93da13]) (by decide+kernel)
def stopd7_74:=stops 40 [0x32bc2b4415e20d04af,0x8d220af3431057884c,0x20eb181041dea0415e,0x758c10558c10578c08,0x419e1041839c2085c,0x7841068ef84208f841,0x20839c41a23c208346,0x820b1df582083b432c,0x9d1041073841058ed0,0xe37882732bc2080913,0xa1cf18415d18415e69,0x464415ee4e20af1062,0x3b6b0830768ed882bc,0xf082bd1ac415e20b18,0x3c92bf1082af1082bf,0x11b105784bd6106788]
set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 141 2542 [0x16a575a1280c625db2,0x6fabdbfcd6e05a353e,0xcad92bca535b232a4e,0x5c2aeb506d1ad94dfc,0xfed90c914c91beaf0c,0xc60d45e9f693144744,0x4f24c097b93de92af0,0xf3c2546a780a82a29a,0x4a53dcbc4af57fff4a,0xa9a56a5dee557a255f,0x4f24ba8b7e06325b77,0x786341a34f234ab4f6,0xbddabc0f625eee97a5,0xea18a8fccc99781ec2,0xd4df54d2b51459e789,0x37ede7862a27a237f3,0x42927e54f257d2f45]) (by decide+kernel)
def stopd7_75:=stops 40 [0x333c65c415e23620ae,0x31057b94882bc41613,0xbc30c414e49220af0b,0x4041633ee0829ee082,0xb52bd10c6f4420b19e,0xe209acaf2651057880,0x1072bc5b4415fb0415,0x8415c38415e88a3788,0x57857882b42bc415e3,0xa4415e2021cad1010e,0xaf4c710579ec882bc8,0xa882bc8c4415e27220,0x7a27e10bd13f085f95,0x7c7f13f39f2fc4fcc1,0x2fc4fc29cbfc1d1fce,0x4427e4f89fbc]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 120 2570 [0xddca754f98c5546217,0xd3c12f7579e1da3153,0x7c34495f69e704bdc5,0x799f0c8057bb17000c,0xf578bd3e35a0c84579,0xd1a786462bcbc2e084,0x64c03d5eec5c203250,0x2f7a41e52bbc48b860,0xe4af7709267e1938af,0xf1710764b24b349267,0x8352d53f9f5797a9ea,0x2acf2a9a883535133c,0xe16785585d566b83e9,0x12e249a420f8859]) (by decide+kernel)
def stopd7_76:=stops 40 [0x1d25db95982f707c7f,0xbf72d1fc2ded17616e,0x885d85b85097616e10,0xb72f1fc2dc204bb0b7,0xbb0b772d2ec2df084b,0xd72ec2dcc17616e10,0xc2de7176d02dcbb0b7,0xec2ddcbcbb0b70a92e,0x2ec2dd4fcbb0b7c232,0x82dc9b0b7785dde0b7,0x5ba65982ec22659768,0xa92bc43c35caf08e62,0x7887c42bdccc7f10f0,0x9a8fe21f78af10fdc5,0xbc43ce15e21e1d257b,0xe10af10fb457887f42,0x43cc15e21]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 100 2589 [0x2e74bfb750ebfdcaab,0xdb5feecc3cfdc175bc,0xb485e1718826273a5f,0xc6b63ccce09188316e,0x982e099d68be7ee305,0xc42f08612305124e07,0x5ed1f6d69bdef1b3df,0xcb9fded12cc25aebfc,0x2aac22ea]) (by decide+kernel)
def stopd7_77:=stops 40 [0xf10f7332bc43f094af,0xaf10f0a72bc43c284a,0x4af10fc292bc43f09c,0x13057843b12bc43dcd,0x26cbec2d1ff0ac7f3b,0x4a11a57b008d2dc234,0xc47fc2f1fc236c15e1,0x717630234bbc331ff0,0xc351fd10408d35c235,0x8723fd208d2fb0dc7f,0x7f6411a5b84686397d,0x11ff0fc7fc3d1ff0ec,0x234bec451ff10c7fc4,0x7e11a389ec471fc3fc,0xa37c2c46043ec2c541,0x44832fc2c421]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 114 2596 [0xbdc22eadeef7ccbc2f,0xda184a292dcedaed37,0xc5150e235b76b76b8,0x5d31ae087acd744a2b,0x8a4289c3145839dd48,0x74dbed38928a028b42,0x8a5936da2f54c51701,0x626b689b626549ad17,0xeeb6d3787cfc319665,0x905188518051781b7e,0x706928d03146605c51,0x1b851b051a8eb91451,0xa391d28d8b794703a5,0x146e43c]) (by decide+kernel)
def stopd7_78:=stops 40 [0x1e25e840f12fd20c7f,0xe60bdc4b1ff1247f08,0xeb427f2f43c4c17a4f,0x268fe162c8b7681e25,0xc5ee278fe1622165fe,0xc530f12df1447f0f19,0xf1cf0f12dc73c3c4bf,0xe1e2e09f1cf1dc73c7,0x305e971842f4b8c217,0xf7371fcb8dcdcbf2e3,0xb8ae3f971e827f1547,0x857b9d842ddce4c17,0xd334215e7c260af3e1,0xe2d8ff8b23fa66982b,0xc5f1fd914496f8ba3f]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 53 2613 [0xc0a168428785573b0f,0x21e51c90ee28e075ea,0xd8ca3b0a3a0a3b0a3a,0xca4761f2e1f0f8d34d,0xdbe1f472eb52b17140,0xd0f87bb0f87b8a3c15,0x35b8c3dda7bb9d]) (by decide+kernel)
def stopd7_79:=stops 40 [0x3f88aa2e97e22a10bf,0xe22a14e5fe308fe8ba,0xc63f88abc2fc808a93,0x10bf6611fc5ced1778,0x730812ec5ccc17e2e6,0xa5b842852df1947f1,0x8c7fc691ff19c7fbc5,0xd97d8d63f8bda02fd8,0xec1016e40e2036d004,0xc6d1fd0582bc295015,0xf1fd33d017e15a80bf,0xf185085f904168dbc6,0x302203ed4202fc6147,0xb8bb088171f6310176,0x101ed97e25e80bf40]
set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 117 1912 [0xdc1f65f094be51e812,0xb5cadd1972f92aac2a,0x8a3e1d0947e6ae28f8,0x21f730da5208e94803,0xd537aff2190f5ef1f4,0x48414846bb7590ca1d,0x9acd75b6eb290cb759,0x8a1148810cc6b96521,0xb5a0cb00948e148c14,0x1c8bb52794219c5485,0x48a10d06beed292029,0xd1d3775dc95fd6e9b9,0x7389e608693dacdca3,0x24890d43a52fca4635,0x37292c292829]) (by decide+kernel)
def stopd7_80:=stops 40 [0xf85084407bc20880df,0x4060df6631fc804406,0x9017d49017ec063f90,0x80df4018e5f3328ff4,0xd9202fda2078779068,0x10338ef39d1fd9202d,0x8ff8e23f904138df40,0x36c4f5017f8e63fa39,0xc680bf6051fc8055a0,0xc82008136cafd017e1,0xfd017c1fe80bfc751f,0xb8fe1ca80bf6071fc3,0xbdb1297e2f6dba5fe3,0x9827c5d4e1366863f8,0x670b3cbb1a1304f8ba,0x1678f]
set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 111 2631 [0xd04a1e526017593412,0x4e0a4e2d0b8a4d1d64,0x71ffdb69ffdb2bd04a,0x2940cec8a293cb51f5,0x5294027949e04a512d,0x564514a614a204a521,0x94a414aa6a52a19d8d,0x63395aac5af76add65,0x4983aee514ac5b2ca5,0x74ca94ecab5ae5db99,0x4a5452b8174a57253a,0xf7d69ab6fdf9f694ac,0xebab56296054d6ca15,0x4a5a0a593d75cea51b,0x1d3a37d565fae296c3]) (by decide+kernel)
def stopd7_81:=stops 40 [0x381d3f0f338c03a4f3,0x92df1e47f381d360eb,0x76670af3890a5fdc0e,0x85b8eefc2fd80ee96e,0xed82bc294774af1ddf,0x7ec026cb7601365f8e,0x1365784dfc2dc26fe1,0x84dd82bc26ec17e14a,0xf84db3597e1364125f,0x2ee5f84db3495f8f63,0x81365f84d8bb95e136,0x2ec26e717e13750bf0,0xc26cbf09bf05d9009b,0x4f9c505f84dbc2fc48,0xe043ece04ec799c34,0xb9c6010f73813c1f64,0xe04f87bb0085]
set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 165 2649 [0x3b5ff0ff5d627138bd,0xe4d1175cd59464c357,0xa4864c35ab6c926562,0x52e5d6649ccad8a24a,0xdb545bb5ab54a26989,0x9d7ab7e89dad576e95,0x9ab6fd473756b32b7e,0xcdd6b55592718a7ae5,0x1d754d8ab244ab255d,0xd25afaf38d26a8a4d3,0x4555c19705e5492ac8,0xd959c53d715a4f7bae,0xba54c4b17aea35d973,0x6f2ff2b4825acc5edf,0x6f713a6eafdbdd2d65,0x43edebf552adb72bb7,0x957]) (by decide+kernel)
def stopd7_82:=stops 40 [0xde14a10af3814a10ef,0x96c0b70960af3812c1,0x62f8e462fc32ec15e1,0x15e8be3f9c2db2f8e4,0xdea582bd8542dc5e4e,0x98b057852982bd8182,0xb2385fb4f85bb4605b,0x138b7382125bb2385b,0xb58af6158b7f938b76,0x2dc30ce16f5ac15e14,0xec0b16e40e1636ce5c,0xd8c1ecb582bc294b15,0xec599c61d8f3398fa5,0x2ac8582ece76b075b0,0x40e6836c858]
set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 169 2675 [0x29ec0cc0a7e48f6fce,0xe314f42b714ea3ae5a,0xe429e017aec53b0a9a,0x4eb978ad43b6d76f29,0x3a53e853e19aa5faa4,0xa800a7f0a7e358ad4,0x3aca840a830a820a81,0x34e668db75f9ab9295,0x85418540853e112a14,0xf42a1889beb6bb6542,0xb7636b2a10872a0829,0xe71d7375b56dd8caab,0x5b7669c76cd1b6ac6d,0x95105b2a1cd66bbceb,0x7150e15142654496f5,0x2a24d76db74a8b25eb,0x2a2c2a282a20d66b93,0xb7ad5fa6e9f1a339d,0xe0a8d35be14675b2a3,0xb5dcff3b4a8c15b8a8,0x2ad65480e7beb32a3c,0x10a910a8b0a781866e,0xa9]) (by decide+kernel)
def stopd7_83:=stops 40 [0x3e16e7059c9fb1e0ab,0x93dd8582bc295815ec,0x29ce3016735ce3020,0x3fb0b053b0b05b852b,0x7c9c5813e318176e7a,0xf0b7123605bb01672,0xf96ec3416e1aac0b76,0x619025bb9eb02dd863,0x2cc6fd816ec0824b7,0x76190a5be41b02dc63,0x672dc9c5812ec321cb,0xec03d4b7602ce4bb01,0xbfcb057b01fce0da97,0x4bf0a7603b9c1b5f87,0x448fff2c14ff2c16e1,6]
set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 202 2706 [0x72ec0289f836a3296e,0x56215ad5f2da412d66,0xb6eb7825161f5ac308,0x1f4ef1e89369758c69,0xd927596d0eb56588d6,0xe9709d11adb6624b8a,0x2be4e57ebb5924866c,0xdd8de904ebadc12197,0xf85ac952576ddaed9a,0x56ef42bdb6adb25633,0x314677a1999eebd495,0x3b6e8edd8c56ec5bd4,0x9de866811cabb6ef4a,0x2f971dfd8797150cd1,0x460150b5dadd6eb239,0xfcc3c98b64525bd431,0xaf923f255d464c1ceb,0x5e8714a79c31451342,0xea540cc4c90cacce25,0xceb70c518b20ac769d,0x2498628b34f34c8a66,0x38d899cbf]) (by decide+kernel)
def stopd7_84:=stops 40 [0xfb0378aa9c2bdcfc6f,0x1ddd047fc8b1fc5546,0x3f8768fe703b4af741,0xaf0ed1bc3b6c15ee86,0x7d82bc64ec15f91b60,0x5ecdf60af743b057e4,0xc10d2ff4582bc356c1,0x8fe708acbd3833e5e9,0xf856ba297f9263fe48,0xc4e5f856a3097ee8a3,0xad785f89185697e15a,0xf856e82fc3542b4bf0,0x91ff257a15e15a1ea5,0x26c7fc991ff25c7f62,0x327c7fc9d1ff]
set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 136 2730 [0x98c2759c3cc7cb8a26,0xc38c18d915493e927,0x58930ce658ad0ade05,0x8b544cc8ce7675b899,0xd654d2c921931be6a7,0xd35a5c632eda7c65c4,0x15a30cdc0b36014646,0x27e6b27726fa6ccb57,0xdd76cb31aca9831b13,0xf26f26bad35c7326ba,0x2eb6ef39c5d673ccce,0x2558ad4b2f5d0ab758,0xf42345b79d2f9d0854,0xe74c18eb34214673b6,0xa7c4c]) (by decide+kernel)
def stopd7_85:=stops 40 [0xfa16fd0424b765d0b7,0xd0bfca11fee742dc30,0xbfca31fc8afa17a21b,0x4adbe5fe528fe273d0,0x5b901a52ec20d297e3,0xf1968bb5168bf33130,0x8ad1763b768bb35689,0x5a36ee5a2dc926d177,0x17e31417631417e40b,0x13f09417ea17176a17,0x1faa0d13ea0d17f094,0x8087ba809d8f75010b,0xf097505fa80a92fd12,0x31597e63aa0bf5058b,0x50c5e5fb16a82fd4]
set_option maxHeartbeats 0 in
theorem stopl7_85:stopL7 stopd7_85:=stopg7 (stoph 131 2734 [0xd74ab03c6277d37976,0x599aeb0cd42ac8eeeb,0xe2acc832b595642a5,0x82b2ff50fb05d3a19b,0xe98ab60ab51d03d156,0x55a86f8ee81a8c55b8,0x818208169c55c855c0,0x5763b0251bd18202ae,0xa55e855e101d4bfbb9,0x157a3a55f10151bd0b,0x42b008068abf03777,0x22ee6f0051bd2b002b,0xb1ffac4abd84ac30ac,0x8bfcac50ac40abd0ab,0x87f6adf2b082ad47fa,0x902ba958e7b2b002b1,0xbd959404ac91fcaf15,0x7218acb1faa2ad07ee,0x974abc1f8ad5f9a715,0x1f7ad7d957e075f3]) (by decide+kernel)
def stopd7_86:=stops 40 [0x92a0bf51b8bf88a0bf,0x1c17ea3c17e41417e1,0x5fa809d2fc215417ea,0x1c215e44a10afca708,0xbb181765d8c0bb2fd2,0xbb27e105d97eb82ec,0x8582ecfd341764fc2,0x76103acbf44102ecf7,0xe630d13e30c17e3171,0xfb1813b1e63028421,0x4843ec604dc7d8c881,0x813c1f6406043ec606,0xbc630087b8c08e0fb1,0x677870842bc6070843,0x810fb08276578c0827,0x860bb18103acfb31d1,0x25e30bb1]
set_option maxHeartbeats 0 in
theorem stopl7_86:stopL7 stopd7_86:=stopg7 (stoph 259 2764 [0x9d09d5a35cf2ced1a2,0x42746fecb50b89d84a,0xddd6b514b1da745095,0x8711459589528cb9f8,0x191c73a6286e8b30fe,0x43944e9b9a65260fec,0x6745cbfb4983fc0859,0x75d2c3941d630fc3b4,0x50ed7a4e5624c1fe8e,0x271260ff8d4ddd14ba,0x48a4795a43ff030ed4,0xadf2d6d3ec92a9876b,0xe0d64b4b4cf8952876,0x3689230401ad0e748a,0x1928d4dd5b8b6e21ad,0xf79f175ba7f5445469,0xad95bd597febf5c507,0x6b60b7d9b7ea5ff6c,0xb54e656f5aa4ddd13d,0xcb537b79bb8dd5f2f5,0x715bd66eafeb6f2bba,0x4fd5dbcddd6edfad5f,0xd70379879a7feb66f,0x2559bbb93ea4bb5ba2,0x936f5da526fa971adb,0xea6ee181c1820b78a4,0x899f21756c6473c4af,0xdd5abe4e2590d74399,0x4659d8cac85eb74]) (by decide+kernel)
def stopd7_87:=stops 40 [0xd17708613631344bb,0xf31810b1f230d1363,0x8758c0e1087d8c601,0x527d8c08276758c0e1,0x87d8ccab087d8c099,0x5a7d8c08cea7db398c,0x1313cef0c08798c099,0x20489e6886043cc604,0x204e9f610a3021f630,0x8b3181425d8758fe30,0xde30204bb1910bb19d,0x303acbb18b465d89d8,0x162ec6054976d06176,0xbb181c2558c0e12ec6,0xf0c2ec609d956304ec,0x185d86a8c2ec63c2ee,0x303d4bb085]
set_option maxHeartbeats 0 in
theorem stopl7_87:stopL7 stopd7_87:=stopg7 (stoph 273 2254 [0x3a6e57f84f884673a6,0x9add28d827c82f1600,0x6b74dcb030b023c580,0xafc352c14f16081602,0x3857705830e93e6188,0x5fd658505848584058,0x16389f4092fa2b8075,0x7afd2c183772bb7e96,0xb073356586858616fb,0x1af8570855c14ffd6c,0xa6697d4b144f805870,0x61a5bf6b2c2037715f,0xdc57685761ea7e6b79,0x880587857a1acb090d,0xdc6f4ff557caf52de5,0xc77595ec1b96225bcd,0xc5890afeb6f2c3c2bd,0x6262b57cb102dfacdf,0x8a0585962bf8b7eb71,0xf0d80b7afd6cd6fb65,0x58a96fd49f508d32d,0x2c60b658b8580858b,0x682c64378d5dbfd2c0,0x7e963816365bd55f2c,0xb1e2258e9abae2c08b,0xbd27dc2350d7e833c0,0x3f1a3991aa3ad963e3,0x8c19e9e2c84896403b,0xb230b220ce76efab3,0x929ad474eb833e0b24,0x7e388da0b263c4fc05,0x19d8c4fd046b9aed06,0xaf9b964e5bd1abe57f,0xc2360d729d27fc5800,0xa0d04a7e59419eb27e,0x54c14e27e02ca4cf5b,0x2ca8778c594057e89b,0x503bc46d0595862ca0,0x965a3bdb0684165816,0xc5970e8f5995]) (by decide+kernel)
def stopd7_88:=stops 40 [0x571f669713e10744bf,0xc4bd71766171761074,0x4d2e26cd2e2ee12e26,0x4f3441171e610b2e3e,0xb610bf2cb8bb08b824,0x8c96e68c13f08c13e3,0x2010c1ee10b183d420,0xa27c4bcd17f084bc9f,0x95e5f897842c7e8979,0x76410b712fbc10e709,0x962fd11c7f4425e10f,0x90eec87f12fbc57897,0xf1c51fd9647b67f1fd,0xa72fcd26893f10f6ca,0x7e1042c6ec2344f841,0x21041a73]
set_option maxHeartbeats 0 in
theorem stopl7_88:stopL7 stopd7_88:=stopg7 (stoph 184 2745 [0x60165e15d66ae0d842,0x2cc897e5988e965e16,0xb1dcac5ab518240d88,0x73cb330608036308ae,0xb3525f96683b94edb3,0xc2cd876eb16a743640,0xc16703ba96664bf2cd,0x867a350d94f1672166,0x5f96746b2fa9daac56,0xbe1b316f76ab15a74a,0x166c167816766aecd5,0xb9bb8b350b352d967a,0xf0ce967c3b0f0d14b1,0x2d04565a005a00acb3,0x40b430dc0542c62d08,0x6612d10b1bb8b450b4,0x53d2d0c54b3f2d95fc,0xbd6cb470b400b460b4,0xd56afe398e61a18133,0x6b9d8fa0f656dc4caf,0xd396a2673a5a40e84c,0x4e84d6e6ea7e5a412d,0x82d24762b41b385710,0x56b14a7436821e12d2,0x57184e84b4b0b49357,0x7204e87b65cead6294,0x2d24762941b485]) (by decide+kernel)
def stopd7_89:=stops 40 [0xbc209d8d78414210d7,0x27e10413135e15e086,0x48b085f8419b2fe134,0x8df0a10868f7b810b7,0x21a35c21af06f90086,0xd04e9be10d0489ae88,0x610d1be1066cd1be10,0x810d1ae132c4d1be91,0xa10868d70891268dfb,0x7e204346f8435d8d70,0xc4d7bc10d1ae10d6e3,0x682a49f68689f08684,0x44f9a0a727c284d13e,0xe682049f0ab344fc43,0xe69e13f78d13e6b713,0x858fd2d11dc213996,0x34bc10e70840e5fb4]
set_option maxHeartbeats 0 in
theorem stopl7_89:stopL7 stopd7_89:=stopg7 (stoph 170 2892 [0xba63a0db02ff287fae,0x2e86da11b5a931bdd4,0x33326f6f0b89263337,0xcea6f0f0dbc30f565f,0x695b7861facdc24e9c,0xc9550a986836e2df23,0x2015020dbe9339bbce,0xc246a134330ff4bd21,0xbc26b33f214669d0db,0x359b87554a2ca1c9bd,0xe5066764df50c3c054,0x91ccdc87d0490cd8c,0x17f907d01503828b52,0x67ccd141b8049d00a8,0x533ada6e12b69fe7c9,0xbb584a6559b98202a0,0xf18b9f98df56a2b750,0xa21e983adbac5104ad,0xa6afd4db42d5b17a41,0x65d8c6ee098c]) (by decide+kernel)
def stopd7_90:=stops 40 [0x8217b9663fa26810f7,0xbd5821ea1435821ebf,0x42fc205997e1046cbf,0x821635c8042c6f9248,0x42842163d4205997a8,0xbdbc10b1ea4021637,0x415727c414213e37e1,0x12e37e10b72e1085b8,0x55085b841892dc4142,0x2fc4f4217e4da10b73,0xc70c217e91a3fa4684,0xdc216e32610bdcb51f,0xbf15b084f8c88427cc,0x3b51fced4217e103fc,0x42fccac216e47610bf,0x64a10bfcb7085f9ea8,0]
set_option maxHeartbeats 0 in
theorem stopl7_90:stopL7 stopd7_90:=stopg7 (stoph 155 2910 [0x5d8d76541f6d958ad2,0xb14915d586a6eaf4df,0x834609ba0978130fb6,0x5ef721a384d52aeed2,0x5edbc2eeb275bc2e57,0x40514541b7c2b2d4e5,0xaccdcc92c9538d7634,0xd2bb4ad6124eb229bc,0x329f3873b451424929,0x71c0e04f75cec849ca,0x82aa8bde61f3b55b1,0xce5167de4a9a0db0e,0xc36e77a22a68bfc383,0xdbd4be730e1028e8bf,0x27ae76dd2cedea6739,0xb0d1c989c6b660c5d3,0x65c5cfd43850de5255,0x6ae3197173cde7ee4c,0x1daabe17]) (by decide+kernel)
def stopd7_91:=stops 40 [0xa197e13617e10f2cb7,0x97a1041cbf1431fc20,0x847e5f99c842dc2083,0x85fa3b8fe8ee10bf0,0xcf34216e29610bd14b,0x42dc704217a8823835,0x103d4e71c1085b8728,0xdf2e4216e109d4b7bc,0x841c5b041c5b957842,0x396a1021cb7099765b,0x84525b8b18429c204,0x42fc6a4217e7b210b7,0xec8f4217ee8e3fba38,0xf3cb7081125d866842,0xb70867e5ee5e8fe10,0x206d97e97e1]
set_option maxHeartbeats 0 in
theorem stopl7_91:stopL7 stopd7_91:=stopg7 (stoph 219 2932 [0x482d184f0e2074a5a2,0x33fb3afdd3cd77942e,0x1d8b997e535143e931,0x79aef2860d05ca0386,0x50f743c864fea4a2a,0xcf35de50b4815141c4,0x37d66fddd5b53977fc,0x516bd5d6dd9e688df5,0x142e581c4810cf35de,0x35b0e284ed92b6f2cf,0x38b1331bd07f497cdb,0x1495ab06c60d81c36c,0x45cd7bfac3cad9071c,0xaf0071a06920718131,0xf689fb7e38b9c0b9a0,0x7ca5f69b0a9f2b77a9,0x639899d5987aa341d5,0x6ea1e52dbca52fbec9,0xe95797598799b9e795,0x3a961c7056fc3edf37,0xdec3550d5c0d0bb7cc,0x2eb30fb7e1e66e79e6,0xe3c4ca2a30a805b3d,0x7a1759e798795b173c,0xf2c863d6dc61c805dd,0x82d285dd5b1b8a3d6d,0xdcf3c0d79d42e801c8,0x5d1039205a60bca285,0x2ee8ce9ad8782af3e8,0x5022eab5f3a839305f,0x73bbd0e]) (by decide+kernel)
def stopd7_92:=stops 40 [0xd085f9938fe64e10bf,0xdccec216e23a10bd11,0xea6317f97e3f865b22,0x8af1038c5fc63ab2fc,0x624f2be33a497e2071,0xacbe3a98c5f348c5fc,0x81c62b840e317d18e,0x317d1893cae8ce925f,0x78bcde29da16d97cd2,0x72d1305b9778deb4a3,0x5439c31ea17e23350b,0xdcb86a16ecaa16ed2f,0xb50b7105a84b8dfd42,0x7e60982bc706a16e1c,0x92fc465d2cbecc3305,0x233b8bf0d711]
set_option maxHeartbeats 0 in
theorem stopl7_92:stopL7 stopd7_92:=stopg7 (stoph 154 2843 [0x16f0ea2e408f92d082,0x6a8b9103943573a5a1,0x17245a36cb520b0dad,0xc1d5acb93039ba0fab,0xe0579011f3c1c36bd9,0x4be66aff2eec626060,0xefcecb960b951d9728,0xe4bfc64c57a012115e,0x74b9935973016c0172,0xa358c263a1183c180c,0x23e78386578b9b0b9,0x3617320a240af20240,0x82e742e70272a5dd97,0x48457bb77e2e7c2e7,0x882e842e80f19d15e8,0x95e1cb868a7e2e8c2e,0x68af600be073207307,0xb85b00afed6d8d9776,0x96ec5d21e47f75cc5c,0xd185d105cc05d205d2,0xe08ab6eb174c6b6e25,0x205d38aab8974a3b4,0x39e5c905d402]) (by decide+kernel)
def stopd7_93:=stops 40 [0x4f88c84e97e40464bf,0x87397c562609f1e930,0xb98a60af5a73057a50,0x304fe639827c6fcc17,0xbccb1fc76dd34bbcc9,0x57b9f982bc76c284b,0x982f5d3cd04bbccd3,0xca1dd44af333305b8e,0xc42bca1c2a4afccf1f,0xaf6460b7287bc57943,0xb860b7cd11fdd4cf74,0xd34cb1837534dd549f,0x17e9aaeae4f99a982d,0x182fc826a9837f34cc,0x5f983b92fa9182fa9,0xbd303465de2305de23,0xfc60]
set_option maxHeartbeats 0 in
theorem stopl7_93:stopL7 stopd7_93:=stopg7 (stoph 64 2985 [0xc39a1556a9343c8a12,0x5db04aaad5f16e9656,0x255b6ad5e7e89a5f89,0xe1561f2e9e2d589ad8,0xd933b917ba7d7024a1,0xa76ac10d89d64cbe]) (by decide+kernel)
def stopd7_94:=stops 40 [0xcbd2058c1ba16660bd,0x815727c414c13e60ae,0xf9b23fe6b8ff9aa3f9,0x7e60bd193305ee6d8f,0x3f8ad9827c644c13e5,0x7f0ff305fe6f8ff9ba,0x7e4a63f929982ff384,0x83982f45b4c17bb0c1,0x4b305ee728ff9c63f8,0x1fcc15e97a58260bd1,0x5d866982ef3a47fce7,0xbdced1ff3ac7f30112,0x6091fccfcc17a7ae60,0xd305e86d982ff3bc7f,0x58660bd11]
set_option maxHeartbeats 0 in
theorem stopl7_94:stopL7 stopd7_94:=stopg7 (stoph 43 2995 [0x3ae532e7a7cf8dbb61,0x5db34f552485d3039b,0x49a7a85d41d27e26d2,0xd2d2749358dedbb17b,0xb4b0174b15253b7]) (by decide+kernel)
def stopd7_95:=stops 40 [0x935cbfa458bf6948af,0xacbfa49765fa6b8ff4,0xf9a522ba921697f490,0x49765f524d72fa9162,0x2fa921697d490acbea,0xc31caf6878e57963b9,0x9ce65a37b432d2bc35,0xfda06b8849ced1906b,0xbdc2df3c47f0d70b32,0xd364424b7649b25b86,0x15e18e2125bb20c72d,0x31c4dcafcf31fc31e7,0xcaf2018e5fca0c72fc,0x20c72fc31de15f7831,0x176d0714af6821657a,0x25d916ecab16ed31]
set_option maxHeartbeats 0 in
theorem stopl7_95:stopL7 stopd7_95:=stopg7 (stoph 161 462 [0xec4cbba0bb90bb80bd,0xfb4384f81778462f2e,0xf16853658bbd23afa2,0xd35d0a702efc545e5d,0xa978417820261cbc03,0xc178a265e205e19e9a,0x6c3269e84f8178e178,0x36144817925b62f20f,0xbcc5e5814e05e51685,0xe685e6163177017742,0x6d2cbba0bcf0bce3c5,0xf30b178678eeaa38bb,0xe38cbbb0bcd0bc4152,0xb89ac5e585e385de12,0x44c65636c5ab1366ad,0x654bd00daeaab2f403,0x50332f48a7ebe65e88,0x54d7b4d2cbd40bd30a,0x30e780abcc5d20af2f,0x80bd70d197ac04a513,0x96ce59932f40f75cbd,0xb2f68b5b2f64cc25ec,0x8d]) (by decide+kernel)
def stopd7_96:=stops 40 [0x1865bb21332df3d47f,0x5fb42cf0ef6970b768,0xd1342c6fb22c5bb22c,0x9ee3fca645bb40b52f,0xe5bb22072fd905396f,0xcf91fc81c424b76440,0x416d2f5a6c2ff3ec7f,0xf47f20c8b76820e5eb,0xa57b40e52bd9382df3,0xc21273b46578e768d3,0xec8424b76844e57b4b,0xb2c8bf4931fd36d917,0x5b86ab22dd924a97ee,0x765a0b7641225ba264,0xff2dd93ad96e9b6c8b,0x32c]
set_option maxHeartbeats 0 in
theorem stopl7_96:stopL7 stopd7_96:=stopg7 (stoph 104 2885 [0xb6cbdb082ae2adb35b,0x225ee85ed962f7004d,0xbccbdf0bdf0bde0bd1,0x5e91f78dd6cbd1338d,0x1e2f842f4c27e65f00,0x879d665f185f105ea,0x4d4be40be30be23c5f,0x50bd50c9b8bd2332f9,0x12cc5f31634bbb74ba,0xc6d2f9c8c7e6b5a5f3,0xbe8358e21345c5d311,0x97d678bdb0bea0be90,0x48fe38fb1b7697d843,0x15b71576db2fb]) (by decide+kernel)
def stopd7_97:=stops 40 [0x12dd968096e926c8b7,0xeb2c8b71c1645bb23a,0x45bb2d052dd968196e,0x924a96ecb41cb769b6,0x1c5f341c5fb43bb2f9,0xfed021cbd6815e5eb4,0xfd25da177a123fa478,0xa92bc56442caf6a31,0xe208595f2842cbf10b,0x97e4042cbf10b0812b,0x1ff4347fd0b1fd1085,0xe2c42bc7142a4af499,0xbf43e717e38a102578,0x738bf11b9c5f940ce2,0x37ee4e2dc30e716e16,0x6888fe88b4e]
set_option maxHeartbeats 0 in
theorem stopl7_97:stopL7 stopd7_97:=stopg7 (stoph 163 2982 [0xab6e261a042fb85732,0xbf001cbef331b60f6d,0x97e4676546b52fc454,0x8d5db2fccce3b71c6d,0x8bdc0bf60bf50bf435,0x9fb1b6a97ee4397d67,0x80bd6225f416ea5f21,0x48cbe90c5eb80f8cbf,0xffc5f5123262fe82fe,0x7ac465f605f585ec0c,0xbe72d8e312f748f931,0x58bfb3d0ab704bed0,0xd0de979c265fe0997a,0x25fc945ff14fd3ccbf,0x9983997fe063618bfb,0xbb9d4cc000d197fe3a,0xc75d3fbc7547e7abe,0x98041ae300432bfd53,0x669660106018600960,0x34e362f382ff0f2719,0x279fb2cdc9d5be9c5]) (by decide+kernel)
def stopd7_98:=stops 40 [0xe2bf44e715e16b38bf,0x1c738af1c39c5789ec,0xfc8040ce3ac64e715e,0xe20f38bdd938bfd151,0x1d38bf3bb9c5f68b8f,0x58fe10f38bd1d38be,0xbc2bf4647f1399c5fb,0xf702a4b7c41525d940,0xcbf631fc5f9ef85495,0xffc9225fe8d8fff98c,0xfe2fff30697fa3bf8b,0xbf89f8bffc14e5f850,0xf6e2fff04097e157f8,0x2d31fff3c2fef7e2ff,0x409778a217788284bb,0x310]
set_option maxHeartbeats 0 in
theorem stopl7_98:stopL7 stopd7_98:=stopg7 (stoph 118 3069 [0x66649f3e9fa6cf9271,0xec602018d913279980,0x32f316d4d2a60204ec,0xf28d389938f34f34e,0x9fbe6301830148cc8e,0xad17636fd9460389c6,0xaf69d37afab5fdb6b3,0x33d5b7c4fd599e156e,0x160b3f593d56f5e9df,0x8f33cc093d9fad4604,0x9dab18167ab5cf302,0xeab9a747555d778c0c,0xf767e3034cc2eb6b7e,0x73]) (by decide+kernel)
def stopd7_99:=stops 40 [0x5a65de2d1f2ed2047f,0xef124097612f889bc4,0xd88bbc4cba5de2d212,0x4de2bf48c7fc4f0bbb,0xa4e3fa3c8bfa4a3fa6,0x38cbfd291fc4f6b17f,0x47fac1fe5fe958ff58,0xf0e5ac5f91dd62f74b,0x4c47f11b6e12ff4bc7,0x7e236e09f11bd332ff,0x14b13eeba3f8cbbae9,0x2fc2ccedcbfd351fd3,0x72fc2cf4e4bfd370b3,0xee2fc2ac2ccbf0b30a,0xf782ccbf201664f859,0x2cde17]
set_option maxHeartbeats 0 in
theorem stopl7_99:stopL7 stopd7_99:=stopg7 (stoph 113 3086 [0x9f0faabae0b8bef5c1,0xef5dafe08ab1e9cafa,0x55bdd67773b03d58d5,0x715cfdd6f15b985d03,0xd69a3699def7c4eb14,0x4513d8f5ef45da1f5,0x7dcfedcf3a486dacef,0x7173cdf0977d2954ca,0xa4afa33a4930975bcf,0xae74cadad7855fb6b3,0x5120495b5afe79463e,0x895b]) (by decide+kernel)
def stopd7_100:=stops 40 [0xec7f2490812ed18c7f,0xb70a1b85b900c325f4,0xf71e16f7ae16f7029c,0x3b72dee69e96e8ae12,0x6f73504b7b9a7e5bdc,0x4b85bdcd452dee6a19,0x16f70204b70abb85bc,0x7f3df8857ea38ff737,0x636f52c7f6851ff524,0x58204dbd4d1fc80559,0xc5e87f962ff53c7f20,0xf94f8fe97a58bd23b2,0xdd93e15e589d0e52c5,0x351ff54c7fd511fcb0,0x2990b52fc2d526cbf6]
set_option maxHeartbeats 0 in
theorem stopl7_100:stopL7 stopd7_100:=stopg7 (stoph 123 1992 [0x9531b8a092a010b74b,0xf0f3bd830f8784a870,0x1612a82bd7e87441a1,0x87982e182c2bb6b094,0xdc30fd430f566feaa1,0x7bdcdc30f97a861eac,0x660c1cfe1e633dcc18,0x6925c7134bf10584bd,0xd3e785c41792cc140b,0xa9f79660c060c9cf4,0x84b982a16d61060266,0xdd28302574f39d096d,0x92be7bd56ca9895e0d,0x3c60d8e983405def50,0x3e8ffda8c1c1374c1a,0x183a3]) (by decide+kernel)
def stopd7_101:=stops 40 [0xd4bf0b53bd2fca647f,0x2d4bf0b53132bce442,0x45bcaf0b516f2ff554,0x211bf55c7f3ad1fc2d,0xf56c7fd591fd1246f2,0x7fd5f1ff5747f6371f,0x51ff58c7fd611fd1ec,0xe3f89ebc2bf5947f6a,0x864825b8e192097ed4,0xeb396e4823b9208fe3,0x1fd83c7f1c378578e1,0x8cafd6b1fd8447fd69,0x38cbb0e336d2fc44c3,0xc7fd6d1fc38de15e40,0x101932ef5b]
set_option maxHeartbeats 0 in
theorem stopl7_101:stopL7 stopd7_101:=stopg7 (stoph 153 3102 [0xfc42974932c7ab14c3,0x3d40529b25d87a6123,0x88aee21fba9dc45830,0xe8b0807aa4be6a984f,0xc4df6e85eac2af5875,0x180f600f5c8feac5d6,0x2cc9d9b2eecd175416,0xed0c5d603d90d12797,0xbea7636c35fd7bd575,0xe242ed8a718ebeaf6a,0x7992bae09161c0f6cc,0xb7f9d182edbb634f3b,0xe95ef4d39db2839595,0xeba27e6fce8caa656f,0xabf5a175c02a42fca9,0x4c2d4e420937dd6afc,0x1705d56360f74f4]) (by decide+kernel)
def stopd7_102:=stops 40 [0xae23fa198fe326f0af,0xbf0ff5af2fc56de11f,0xdd84bf75f1fc3fdd7c,0x632ff5cc7f7611fc3f,0x47f46d1fdd8c7f23b7,0x7b1ff5e47fd771ff5d,0xf5fc7f63b1ff5f47fd,0xdc7f277d85fec47d2f,0xbf397d85fec1e72fc9,0x3a31fce8f617fb11fc,0x91ff66c197fb03b0bf,0x41cbf6891ff6147f32,0x3e20fa09f7651fdd94,0xc023f9023127c809c9,0x6c38fe]
set_option maxHeartbeats 0 in
theorem stopl7_102:stopL7 stopd7_102:=stopg7 (stoph 119 989 [0x3317a21323f5ef48d6,0xfcf30b8753f2b973d,0x8ebeebcf54d8a66179,0xb2c83f3c41f1eb95d7,0x5d8f7a172baf698605,0x3109781d30c4733ed2,0xc32097935f176074c,0xc343525e84c7ce0c33,0xd25ec30d4d7ab14d1c,0xebf25f01764d7cc351,0x338fa4bf03e784be9a,0x4789813dce3afcc36,0xb147d5c5db0e941c13,0x887bb0f716ec2b167d,0x79f261c184416280f8,0x1f44b]) (by decide+kernel)
def stopd7_103:=stops 40 [0x547f14b2d52dda2c7f,0x1fc52f624b72d51dcb,0x3c7fd8d1ff62c7f63d,0xd931ff6447f63f1ff6,0xee09f1ce09e1ce09f,0xf6bd0e52fc21dc13a1,0x664bfd971fc397654b,0xf66c7f0e50f52bc397,0x151fc437674bf46f1f,0x10dd9f2fc434c3cbf6,0x847f3091fc434254af,0x21f1ff68c7f6171ff6,0xbf6947f44b1fc87c7e,0x224ab23d78578d4bc2,0x6d38fef0]
set_option maxHeartbeats 0 in
theorem stopl7_103:stopL7 stopd7_103:=stopg7 (stoph 129 2936 [0x3edbdd4add97ac95d7,0xebd95ef6d9870186e4,0x1379e9a8987233e5ea,0xb1807c8015a18743a3,0x30ec713cf4f450bb40,0x2530fc30f830f430f0,0xded73266874fd7a681,0x9af53755b5a654d6c4,0x8de579bddbacbce2b3,0x66cd68c400deb43cda,0x6a0f730f9497310036,0xe5626fb7345416c9e0,0x20816f17feee6956ec,0x40f988f3dd31087626,0x8cc43058e03e723163,0x3c0fa002b81c283110,0x16b43176c16]) (by decide+kernel)
def stopd7_104:=stops 40 [0xff6ac7f6191ff6a47f,0xc7f6471fd9147fdad1,0xbf2ff6cc7fdb11ff6b,0x2fc3047f0c11c5f8e0,0x1c1a6578958e2fc748,0x9d15e39d17e54638bf,0x5f0608e2f8705f97c3,0x3834cae12b1c5f0e90,0x3a2b873a2f8a8c717c,0xaf2f4b5c7b2431fc7,0x70af2e42bd924bd243,0xb50af2f42bd92cb92d,0xcbd08764d2f4bd47fd,0x10e5e843c82f4bd421,0xfb765eedc84397bb6e,16]
set_option maxHeartbeats 0 in
theorem stopl7_104:stopL7 stopd7_104:=stopg7 (stoph 344 2120 [0x88749a121f2c8deaa6,0x6230e988a05dee3e26,0xc283c2690ad280b32c,0x311c4dd31142df028b,0x804d28ef9b283ea25f,0x9a3cc4811c1e518050,0xf00c78b5626864d30,0xa02d06798942662481,0xb7d0a310a1109a72b3,0x9803ddf6312c312474,0x904d4135d07d62398,0xfcc4b1331187651905,0x9935556541f6005a96,0x2121347668e25bf051,0x39e31381731347668e,0xa016c185dde6625062,0x8d097771cd3558d07d,0x7b313c30e8172dfc2,0x8f1e6290e31447798a,0x18aa18a804c5335ef7,0x5e18ae18ac18a0189e,0xc540c3b0b8231fef94,0x8b23bcc590c580c550,0x1743170316c3168479,0x862c1eca3025f31783,0xc6004270c5f1d8e5c1,0x84bef7318831848d1c,0xedc8f3160c7989e187,0x6320cf7bc61e086319,0xcc660c650c580c4f02,0x86350634863406339e,0x1e85c285c205188635,0x650c590c500c5911e6,0xc8d7cc6d0c6c0c660c,0x9198dc3bdd8f314028,0x7661f1efebe6380637,0xcc31b0319c31683158,0xe1a331a0316c2e1828,0x31cc8dd98e418e2170,0xc635062e81213831d0,0xee3b31d831d48cb880,0xbc18b818ae18f00b98,0x146818da18d618d218,0x89aa3d67ee987e1712,0xcfb62e37d942613567,0xbae94281358795f73a,0x650a84d71e26b4f59f,0x5ceb3f67bdfc8eec7f,0x4d79ecbe63c9e10a0f,0xba50b04d81e57dceba,0x25f5863d0cffc4d88e,0xec4c42911e5c518f56,0x971463c5936823d531,0x71c7b0da1e11ef5f1,0xb08d354c7c2377936a,47]) (by decide+kernel)
def stopd7_105:=stops 40 [0xff6f47f44d1bc4946f,0x4bfdc11fcebc7fdbf1,0xe47fdc51392ff70c4e,0xdc71fdaac7f64f1fd7,0x9c7f23d7672fdab47f,0x61f1ff7247f61d1fdd,0xff7347f30d1ff72c7f,0xdb44f2ff7447fdcf1,0xf0db3a52fca4c36cbf,0x194bf0db3632fce947,0xc36db8cbf4651fc36d,0xcd2dc474b34bf68d1f,0xcb72cd1dcb347f11d2,0xff7547f4711fc47774,0x6211]
set_option maxHeartbeats 0 in
theorem stopl7_105:stopL7 stopd7_105:=stopg7 (stoph 142 1008 [0xa2eecd178016642dbf,0x1731f88cc7d0b8b1d9,0x9ba3d56ca985e108d1,0x42e37567942e137678,0x7bdc7ab1e73747da1c,0x32d8a663f96fb7137c,0xef5d6c66220aebc4c4,0xe990010b01b59642b9,0x4ccf27683d6bd1fd7b,0xb90bf2fbb667aa8ee3,0xcc820c8135d3f19022,0xf6c5387320c17dd4f9,0xc775c59a13163ea10,0x79f58fba8faa0bfe32,0x6eab0fb76cb9115d7d,0xa6edb321087db21645,0x3214b759642d842d1e,0x2170]) (by decide+kernel)
def stopd7_106:=stops 4 [0xff7647f59d1ff75c7f,0xddb1]
set_option maxHeartbeats 0 in
theorem stopl7_106:stopL7 stopd7_106:=stopg7 (stoph 3 771 [0x73dd2]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ (stopd7_1 ++ stopd7_2)) ++ (stopd7_3 ++ (stopd7_4 ++ stopd7_5))) ++ ((stopd7_6 ++ (stopd7_7 ++ stopd7_8)) ++ ((stopd7_9 ++ stopd7_10) ++ (stopd7_11 ++ stopd7_12)))) ++ (((stopd7_13 ++ (stopd7_14 ++ stopd7_15)) ++ (stopd7_16 ++ (stopd7_17 ++ stopd7_18))) ++ ((stopd7_19 ++ (stopd7_20 ++ stopd7_21)) ++ ((stopd7_22 ++ stopd7_23) ++ (stopd7_24 ++ stopd7_25))))) ++ ((((stopd7_26 ++ (stopd7_27 ++ stopd7_28)) ++ (stopd7_29 ++ (stopd7_30 ++ stopd7_31))) ++ ((stopd7_32 ++ (stopd7_33 ++ stopd7_34)) ++ ((stopd7_35 ++ stopd7_36) ++ (stopd7_37 ++ stopd7_38)))) ++ (((stopd7_39 ++ (stopd7_40 ++ stopd7_41)) ++ ((stopd7_42 ++ stopd7_43) ++ (stopd7_44 ++ stopd7_45))) ++ ((stopd7_46 ++ (stopd7_47 ++ stopd7_48)) ++ ((stopd7_49 ++ stopd7_50) ++ (stopd7_51 ++ stopd7_52)))))) ++ (((((stopd7_53 ++ (stopd7_54 ++ stopd7_55)) ++ (stopd7_56 ++ (stopd7_57 ++ stopd7_58))) ++ ((stopd7_59 ++ (stopd7_60 ++ stopd7_61)) ++ ((stopd7_62 ++ stopd7_63) ++ (stopd7_64 ++ stopd7_65)))) ++ (((stopd7_66 ++ (stopd7_67 ++ stopd7_68)) ++ ((stopd7_69 ++ stopd7_70) ++ (stopd7_71 ++ stopd7_72))) ++ ((stopd7_73 ++ (stopd7_74 ++ stopd7_75)) ++ ((stopd7_76 ++ stopd7_77) ++ (stopd7_78 ++ stopd7_79))))) ++ ((((stopd7_80 ++ (stopd7_81 ++ stopd7_82)) ++ (stopd7_83 ++ (stopd7_84 ++ stopd7_85))) ++ ((stopd7_86 ++ (stopd7_87 ++ stopd7_88)) ++ ((stopd7_89 ++ stopd7_90) ++ (stopd7_91 ++ stopd7_92)))) ++ (((stopd7_93 ++ (stopd7_94 ++ stopd7_95)) ++ ((stopd7_96 ++ stopd7_97) ++ (stopd7_98 ++ stopd7_99))) ++ ((stopd7_100 ++ (stopd7_101 ++ stopd7_102)) ++ ((stopd7_103 ++ stopd7_104) ++ (stopd7_105 ++ stopd7_106)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 (LevelN_append stopl7_1 stopl7_2)) (LevelN_append stopl7_3 (LevelN_append stopl7_4 stopl7_5))) (LevelN_append (LevelN_append stopl7_6 (LevelN_append stopl7_7 stopl7_8)) (LevelN_append (LevelN_append stopl7_9 stopl7_10) (LevelN_append stopl7_11 stopl7_12)))) (LevelN_append (LevelN_append (LevelN_append stopl7_13 (LevelN_append stopl7_14 stopl7_15)) (LevelN_append stopl7_16 (LevelN_append stopl7_17 stopl7_18))) (LevelN_append (LevelN_append stopl7_19 (LevelN_append stopl7_20 stopl7_21)) (LevelN_append (LevelN_append stopl7_22 stopl7_23) (LevelN_append stopl7_24 stopl7_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_26 (LevelN_append stopl7_27 stopl7_28)) (LevelN_append stopl7_29 (LevelN_append stopl7_30 stopl7_31))) (LevelN_append (LevelN_append stopl7_32 (LevelN_append stopl7_33 stopl7_34)) (LevelN_append (LevelN_append stopl7_35 stopl7_36) (LevelN_append stopl7_37 stopl7_38)))) (LevelN_append (LevelN_append (LevelN_append stopl7_39 (LevelN_append stopl7_40 stopl7_41)) (LevelN_append (LevelN_append stopl7_42 stopl7_43) (LevelN_append stopl7_44 stopl7_45))) (LevelN_append (LevelN_append stopl7_46 (LevelN_append stopl7_47 stopl7_48)) (LevelN_append (LevelN_append stopl7_49 stopl7_50) (LevelN_append stopl7_51 stopl7_52)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_53 (LevelN_append stopl7_54 stopl7_55)) (LevelN_append stopl7_56 (LevelN_append stopl7_57 stopl7_58))) (LevelN_append (LevelN_append stopl7_59 (LevelN_append stopl7_60 stopl7_61)) (LevelN_append (LevelN_append stopl7_62 stopl7_63) (LevelN_append stopl7_64 stopl7_65)))) (LevelN_append (LevelN_append (LevelN_append stopl7_66 (LevelN_append stopl7_67 stopl7_68)) (LevelN_append (LevelN_append stopl7_69 stopl7_70) (LevelN_append stopl7_71 stopl7_72))) (LevelN_append (LevelN_append stopl7_73 (LevelN_append stopl7_74 stopl7_75)) (LevelN_append (LevelN_append stopl7_76 stopl7_77) (LevelN_append stopl7_78 stopl7_79))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_80 (LevelN_append stopl7_81 stopl7_82)) (LevelN_append stopl7_83 (LevelN_append stopl7_84 stopl7_85))) (LevelN_append (LevelN_append stopl7_86 (LevelN_append stopl7_87 stopl7_88)) (LevelN_append (LevelN_append stopl7_89 stopl7_90) (LevelN_append stopl7_91 stopl7_92)))) (LevelN_append (LevelN_append (LevelN_append stopl7_93 (LevelN_append stopl7_94 stopl7_95)) (LevelN_append (LevelN_append stopl7_96 stopl7_97) (LevelN_append stopl7_98 stopl7_99))) (LevelN_append (LevelN_append stopl7_100 (LevelN_append stopl7_101 stopl7_102)) (LevelN_append (LevelN_append stopl7_103 stopl7_104) (LevelN_append stopl7_105 stopl7_106)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:4244=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 105 105 4244 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=4244) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0xfe1e63fb578fe487f,0xe0a017c6e637f01bf8,0x32e017f02d17e72017,0xa92fda402fe0182fc,0xbf8058bf097805fc0,0x7f03b17f2a017e1430,0x55c02fe2402fe00539,0xbf81b8bf801025f8,0x17f03c17e42017e193,0xfc48e017f7a017f01c,0xd5805fc01312fe03c2,0x417f00244bf4500bf0,0xf8afc02fc216017f03,0x8917f003d4bf8013a5,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 517 105 [0xfa41875f12c79ae0dd,0x4729ae743b2bafd7c7,0xac9c469b77ba1e6af1,0x5de5b7a57483271062,0x66946dcfcdd20ca529,0xad1c8ae5728973d594,0x4a5e4c4a574837048a,0x2ba574d0ca5294a529,0x2cad2f4833994f9699,0xa93aa9a8739b9c96c5,0xeaabeaef2f895c9de5,0x8954f9b17a49b2fb38,0x8d89b924b29f32b2a9,0x2acc7132e736228b54,0xe2d49de5e5777ebaf9,0x4ce49d6e5e663e42af,0x4b5f7482bb26749527,0x90b1ce64ef763d9f25,0x257d45bbdd2192d935,0xb575f5777865afaa5e,0xfeb9dd42e67977dac8,0x21760b2c9ae575f333,0x5f57d5df6c5cc6865d,0xcaafe377455fc6257,0x7cfdcaf1254b5f33a5,0x737abafbbec46f5721,0xaf975ae9b9b194757d,0x6bc9eaabeaef55ce63,0x24f92d7e9dc673ad97,0x5e5777ea46994ba2d5,0xd671dc4f57d5dee906,0x57f6aef27b9dd7de66,0xc8585c6bbce76738ee,0xba5a849e9e5d257f55,0x7e093b1cfc632bafab,0xc4dcd5d7cbd1d7d521,0xc66c19195c89e75093,0xf16503260bae3049e,0x69927786066377bb1e,0x85da4a1dd459d7edf2,0xee0798bd097895d5d4,0xbf9de5cf96be4f1b38,0x532167478f9c19c772,0x3abbcb832e96acabea,0x21641f89dd7e2ef1b9,0xe2ffb577ba517d5f5f,0x718a29ebf9b3c728fa,0x5d0d524cbde93a1c4d,0x57daf8ff]) (by decide+kernel)
def stopd8_1:=stops 40 [0x5c8bf5808bf0448be,0x418bff408bf0530be,0x8af0008bf0418be,0x8264be0008ae0008be,0x4117e08415e08417e0,0x5f820e92fc1202fc2c,0x5f82b45f82e85f9c04,0xf0cb045f82085e8208,0xf0460bd0460bf0550b,0xa717ed0117e0835cb,0x822fc1562fc105497e,0xbf0458bf042665f84b,0x1451fc514117e0863c,0x3da5f8968fe084b4bf,4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 784 243 [0x294b62965697a45743,0xc567da5f646f9938d2,0xfe394d22aacf965ec9,0x55b17b2fa52ba193b5,0x9f29f2197b54b6f7d8,0x975e394393a52f7ff6,0xb4932f62c1dee64722,0x51929b0ff5295df6cf,0x8cb6cfa19159e56953,0xcd914b8e5d4a52dbda,0xc8a6cbd95df41c2ad1,0x97d94a5294a5294b60,0x997af3e0c8a5294a12,0x99a52ba50e46b4b69d,0x28b27e774b18724757,0xd9e5566e7d94a5e19,0xace2cf2cb7f22a88aa,0x52bb294d294a5294cc,0xa5294a5162fceaca62,0x94d2d8ae94a5f4b0c8,0xb8648a5294b62b5d22,0x5164a5294a50c8a50c,0xe48659e48a5294a529,0x294a5294a5294a5358,0x4a9a9958be295d0ca5,0x97b96512ba434cb2ec,0xa0ca54731374685076,0xd07696592a4a9f249f,0xa394a694a6c523348c,0xf51654735114a4f4f2,0x99c2e959f4f19388a4,0x75dc8a5a3b6ad2f62c,0x3e597b2d39f7a4ce12,0x288373a958feba4a93,0xb22db8e4e34b6e5338,0x9c6f2f1fae7deba52f,0x94d2ed93aaad2f6e0c,0x20748fd7baa334e963,0x2ca55b9f39f177476d,0x4c5f7692d9d4acfb4a,0x2cb070a391b872e391,0xa4c2939a50694ca743,0x161466518fda3fa914,0x94aa32c32fb34b2455,0x2848a5f645294be922,0x6149907e914a5294a5,0x4aa76d0fc8fe5867d9,0xcbd567926529434ca9,0x5bd78faa4ae942af7e,0xbdfc8e50faf1e5fb32,0xa75ead743f0cbee583,0xb4d97b759d4b9af588,0xd42d56cff7b9d4d943,0x8e4a3fe8c9852db4c5,0x43697b2578e486a2ee,0x19b54ea255ecd694bd,0xb697b9647352355ea6,0x51e598833a2ac48feb,0x2455e926e97b22ab13,0x4bdc432b4d8ab9676d,0x62d7bd2a3cac9dd56b,0x3512bd75dddb4bd94a,0x7d3da12568e4833269,0x7d75dcccaf7ae97b26,0x267d29756917d8432b,0xf26854b532899c255f,0xb96391a55499e5edd1,0x9969e8d5a4d51af79b,0x5b8a52fb2dbac9c499,0x324e27a934a2b35d6b,0x9669b3d3944d365d7a,0xeb3938a95ea67ab2fd,0xb6ae85c4836be9daca,0xfcb8a5a9697d66be56,0xa5edcd950ffcf5eecf,0x31c8d26dcc9cb4b0d5]) (by decide+kernel)
def stopd8_2:=stops 40 [0xc6bc117ed87f04d8bf,0x9c7f041ce5f820c52f,0x7f159045f8218d2fc3,0x7e41a3f8220d2fc564,0xf045f820d92fc10b09,0xfc10c397e087c4bf1e,0x82ec5fca045f850822,0x608bf8808bf0414e5f,0x2fc16e2fc104097e15,0xf82f05f90045f86482,0x123045fde045f82705,0x4117e084c4bf04f0bf,0x5f820912fd1022fc35,0x2be08bf085045f82d0,0x20f52fc104e97e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 882 288 [0x1002ae0276125d20fd,0x70f3ff50848074cb03,0x96159815c82fd85020,0x4c054833ed0aec0ae8,0x4d42bc3d8570056a05,0x20580057e2b0af80af,0x502c42585860584058,0x2b94397483f42c602c,0x1e021301890c09e049,0x30238022c03f422402,0x86853c052e5827e027,0x240c482bd02c81c163,0x40b30f616581650e0b,0xb440b400b3c0b380b3,0x80b540b500b4c0b480,0x984e47b0b600b5c0b5,0xd0fc2bc15212e00ea0,0x189fee860a080949ee,0xb700b6c0b680b640b,0xd667de65eab3c2dd13,0x18a0158013d3dacce3,0x2021401fb01d501a30,0x16f88e16f1af1c28,0x9f40b84f72c1dee17,0x42e302e22d0b180498,0xf1ec2bd025d350758f,0x173817301728172016,0x2a18ab0b640af4d5c,0x316185d385d23385d,0x44bf613d9e8492042a,0x835202e2262ff7685d,0x1a4016f0159393ae1,0x857c5a1759ee5c425e,0x7060a1c0694b05d823,0x4b54d885d82616f80b,0x2f03d85de05dc05da,0xbcc080c8982f202f1,0xdd13730bd08850c595,0x59b470bdc0bd80bd48,0x4b35d4c3f33d3c6d8d,0x1a601702c6b7d8576,0x23830804885f0442e0,0x8c204232f3327e085f,0x6c617d19851e46d2ed,0x45a17d9ee20ff81469,0x23857e04be034e02b,0xec9682b605f805f,0xf617f817f017e813,0x602042c00dc2a52d0c,0x5807684c15c0302058,0xc040b04087409840a,0x82ba33c36fb0c0c161,0x805843aee13100ed96,0x53d843e053433c5860,0x700578b43070306030,0xb7a182010b0c098c07,0xc240c2034264350774,0x19e1850e0cbc70b2c0,0xffeb2cffb0c305430b,0x187018681fbaff8fa,0x10b00fe00ef17fe0c7,0x2043861e3a11c81168,0xcc313031203111c686,0x50314130c28f62dcf7,0x300618b8cfb4316031,0xf2fd86360634063206,0x6013280ef92fd8b559,0x5666aea0c863838216,0x31e25fb0c7487c770,0x1e02c7ffeeacfb431f,0xf62dc1568ee342170,0x99806ac4c15f030c8,0xed0be80b340c880c84,0x1722d2cc19201919e,0x51c6f1351e1cfe41ac,0x9c0c98559e18f9ec32,0xa865233e586507b0c,0xdcfe26a3981ad2c195,0x5c065a26196019592d,0x6627b9619801978186,0xc02e602c06a75cdf68,0x582c223859c04ce035,0xec36859e3826801e52,0xaacebd567ce49e1991,0xc006480588c495ca1c,0x28cf086007f4079806,0x45850604d22a199811,0xe1680e54d0cd40cd07,0xe066c538b67e617518,0xc8a8656064a0670066,0x67806764bf619d019,0x16319f2c33e3d867a,0x4f8e16886b826a01e7,0xb216867e7b67b99f,0xadc70b4871a13580f4,0x68406827a986800b0b,0x84d86a0d880ba81c38,0x4470b4c0d100d0c365,0x5d8b78dec3452d0bd,0x81a301fb87081406c8,0xcd0d24870d2074c1a3,0x164e10d300d2c0d28c,0x380fccf54345130d34,0x3c42bb1d051404b00d,0x2c31f035005869e43a,0x6cc05dcf7dab3d5f7,0x447ccd0a400a200818,0x2c032409c217e110bb,0x1a98986a406a27b4c3,0x6ae06ac06aa061aa0,0xda00bc1635bee586b0,0x83da5bdf616a013680,0x3c586b25ba8385d8fa,0x7b539c7a9cf8c83fdb,0x3203fc03dc036c032e,0x37012501ad81ad0184,0xd74870d707429f19e1,0x23470b54f61620ec70,0x870d7c0d786784302,0x88b7d86c20b0d000d8,0xbacf0d940d900d8c0d,0x3dd43682d0d9c0d980,0xe0496043403de58198,0xb580b1476384f804d,0x30da4f6cf568e10b84,0xe036d036c036b036a0,0x3386d76383e05bec36,0x36e26186de02ca0672,0x371037002d72584e00,0x5103743d86e606e404,0xc6b3c1b8017a2d6983,0x1bb89b3c376037511d,0x9ee586f406f2061bc0,0x7b01662d3ae2fda1bd,0xe9d1c2d8027101b901,0xba2d686fa7b0df08b3,0xd48b51dc6981]) (by decide+kernel)
def stopd8_3:=stops 40 [0xfe5723ba548fe087f,0xf8dfa86fd43f941dca,0x145f06145f12145f0f,0x8bf0e9145f80145700,0x8bfb428bf15d0bf382,0x7e2aa17e19628bf082,0xda0a2fc35c517e6051,0x6145f8548a2fc54e2f,0x17e284ccbf097145fd,0xfe50a2fc284517e585,0xc4145f8a0a72fc5762,0x717e28204bf0ab145f,0x2fc80a2fc324517e2b,0x5382fc578]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 787 271 [0x4a64ff07e007dc2743,0x58a61ffb0b640b1870,0x53ddacf961851ec585,0x61bf815781bf0e0c34,0x7021b0f38a387004bd,0xd74308708070607040,0xe1c0e180e140fc2e73,0x1c5960e280e240e200,0xc430e387071a1a1c60,0xe480e44670e400e3c0,0x1ca81ca08f0e4ca70,0xcd01cc81cc01cb81cb,0x81cf01ce81ce01cd81,0xd181d101d081d001cf,0x70e061d301d281d201,0x4075207500712074e0,0x75c075a07580756075,0x6076407620760075e0,0x76e076c076a0768076,0x807760774077207700,0x780077e077c077a077,0xa07880786078407820,0x7920790078e078c078,0xc079a0798079607940,0x343d0221e796961879,0x46e343d203d1330bd0,0x1b55a387aa07a807a6,0xc81ec01b821eb81eb1,0x1ee81ee01ed81ed01e,0x3e0221e781ef81ef0,0xe503e403e303e203e1,0x3e903e803e703e603,0xee03ed03ec03eb03ea,0x3f203f103f003ef03,0xd0c3f603f503f403f3,0xc3fa03f903f803f70,0xf43fd03fc03fb3565d,0x10000c3ff2d687fc4b,0x20102009ebba84df7f,0x1810141010100c306,0xc102810241020101c1,0x1e2070206961030102,0x3041204110410040f1,0xdc0c41604150414041,0x41904182d2c4170d07,0x107410707441b041a0,0x8810841080107c1078,0x260425042404232d10,0xa40c4280404042704,0x310b410b010ac10a81,0x10430042f042e01f80,0x435043404330432043,0xa04390438043704360,0x43e043d043c043b043,0x3044204410440043f0,0x447044604450444044,0xc044b044a044904480,0x450044f044e044d044,0x504540453045204510,0x4b0ea4f42330456045,0x7f547885e7a5d507b0,0x81c086b845815115c9,0xb206a87b2261d501c2,0x5b045a058860081208,0x8bc2622e88f1170d44,0x118eecb47844c08be0,0x2cddc687b407567a1c,0xc06fc061578e88627a,0x88c02a1ed898758070,0x8219020516ea8f161,0x386c37f27fba13b023,0x2058e843f703dc0c1c,0x119016231823102198,0x4b119c11985446525f,0xe8985ce061c41e88d0,0x1621a0988d207eaa1e,0x11ac11a808ec97ba8f,0xb97ab2f88da2623606,0x41d1c3de3c1c49ee3e,0x67445a04353c2061e8,0x94c0fcd8623708f96,0xf150fe00f7c4c38a35,0x5183a2f10d830b0c46,0xe00bed0f3c0eb4f658,0x307066a8f9620c1e88,0x88e20620c8a9b10eb8,0x2dd0a104c473047225,0x345a6c43af0c1c208f,0x2a1e801d816885e808,0xea08365add51e188e8,0xf09687627a17053208,0x623b823b021d81fc81,0x1d901c58eea8f11e01,0x818878081a5387c426,0xe85225a8fd65f1623c,0xa1387c65a1d99edddc,0x4c3b4038c02ce1887,0x8f623c311e80fe80f9,0xce087c081c5a23e1a8,0x307266a188fc08fa08,0x20011fc10fc1610f94,0xded9f12085448125f1,0x21f3198906072823d,0x8800838090823c3fd,0x12144f516e88c208b6,0x9100624392fda24306,0x72a23d1c5ab2fcb478,0x70622088f161707ce0,0x9ae0c28565f323dd87,0x2c4423d087d0072c63,0xe8898786072e062448,0x1e20e82078189145a1,0x2c6f10f10966122cd5,0x91c06246824612c41e,0x12445449025f3091e0,0x41f05f3f71b10f14c7,0x9624a06f124c4c4920,0x3c6039811cdf6ea8f,0xe073238420041003d2,0x111c1044543eb25878,0xc3c8039a1ccf27ea8f,0x3fe049525fa70fb0c,0x60e8b5444804220412,0xc34b47ea24b0249024,0x97aa3c499049803125,0xa4b0f240e6cc735c4f,0x4f706224820992f87d,0x43ca039c026badd51e,0xb11281050542e0fb8b,0x9340]) (by decide+kernel)
def stopd8_4:=stops 40 [0x9e17e24628bfbc28bf,0x5f86a8a2fc509897e2,0xf15a0bf141225fa214,0x9d2fc57c517e10a28b,0xe48e48bf141ea5f8a0,0xdb14917e9563f9238f,0x54917fbba48bf0d11f,0xe8fe5ba48bf1951fc6,0x22ff77c917e26e3f96,0xf5848bf2f9245fef09,0xf0c48bff448bfe448b,0xf1048bf0048af0048b,0x80917e16248bf1048a,0x10917a4ad17e70917e,0x32c917e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 618 1179 [0xe72195a6451fd4194b,0x6c120e280567ecd2cb,0xda0e32faa42dd20fde,0xcd5da565f34b2761c9,0xb9fb9f424f140e91cd,0x48f2c8c19268f22f95,0x95a84377fcda68d20b,0xec1e2cab641cb4a320,0x4514be5a54682523dd,0x755e6064abe7fe51e5,0xa12315ba90b2192872,0xee90ba0e3b99e0f313,0x47943256066ee7d272,0xd1cbdab50da47e3bad,0x9a90ca966f37f28fe7,0x1e522a889da3728323,0x9441c4e9a75a6259d5,0x547cb228be19272f91,0xa38e8eda45291c5fb7,0x13b6826b8c5123e8a4,0x5e2d7c7fa4e91f4a9b,0x575c5ae5996b84689c,0x893bbfa773d7289a8e,0xf71eeb9c5ae5ef758b,0xd21a4eea29d2755d7,0xa52e3ca53175a76788,0x1df96ac03500348e94,0x5f2d07ef9d06ad806a,0x2cd378f755298ba9bb,0xbd71ee8b72a18ab75c,0xfae9576df5d163d52a,0xc5db0b55eda2898e3a,0x555a3963744d179aa6,0x9f99824e76e1a8b831,0x785d76d12893a51947,0xd7f7b8f77daf8ff55d,0xba5ae6f99dc9ae549d,0xbb1f52bafd7f7b8f22,0xbfb8f74b5feba0cadc,0xf8fd6181e01155d7e,0xa181e03dcd05d3a5f3,0xbed721650f8f7495ff,0xd9e7bf861f9b77dd7a,0xbc593a58f083d8ce71,0x4db6781507e2864a96,0xbff5e4a94593a41f3c,0x6c73e6f97b93706a0f,0x4f7f862f0fce514797,0xad6b9552d88a5f0b5,0x932af51987473069bb,0x3575fee3dd287f13da,0x7548aaf8735be9d74c,0xc5ccbc863fea72af2d,0xbc9e4327a7b1ca3bfc,0x5e4a723fe1aa45d72a,0xbc9d2a78e5e5c45295,0x76f92799975dc2ceee,0x58675fdee3c593a416,0x3cbd2740b10b69b536,0xaebfb8f02ac2f16b96,0x2df2ef3a8439fee93a,0x874da4965364cb72d7,0xa1e914a5294b8f201a,0xd43a05]) (by decide+kernel)
def stopd8_5:=stops 40 [0x6848bf2460bd2460bf,0x62fc25c917e482a4bf,0x5fca245f850922fc91,0xf8848bf2414e5f92ec,0x6e2fc904097e15648b,0x5f90245f864922fc9,0x45fde245f92705f92f,0xe484c4bf24f0bf1232,0x912fd1122fc354917,0x8bf085245f92d05f92,0x20f52fc904e97e2be4,0xed963fb648fe58a3f9,0x2fa578be406379008d,0x907982fc210797e732,0xac41e5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 500 179 [0xa18a6c0a6a3a07a962,0x81b63c25300f51533,0x14dc178f545150c28,0x4e802e089b614e414e,0x1743aed80b51514ec1,0x63c0b93daf8ff55d78,0x14f8775fc29e9e8a78,0x54035e293967453f15,0xe12f067fdd7f150454,0xbdf3150887771e2648,0x8202a198f0ff4afecf,0x843ba2930290828b02,0xa2a31e1514d7f458a8,0x7ebe3c5481d151cd7a,0x9418f7071e26182d5d,0xbafb63e1c5491cefa2,0x281628b9a84d706142,0x2949689cc444d11d15,0xbfa58a962bafd7f71e,0x7454d054c35cc6f1b6,0x55015153cd7d831538,0xa98e8aa46b8aa2475c,0x4d235cde9abaff71e2,0x2a04fc0deeb44dd11c,0x2958aeb89a63853705,0x6a0e549ecf03e0f71e,0x2aa0ed38bd7e626f02,0x4f004ec03fe00f809e,0x15540c520051805060,0xe3a2c538052c151558,0x1fe8ab00aa20a980aa,0xdafd7f71ee8ab27b5f,0xebdce8a5a6bf1c4d51,0xbb3c7135876bfbdc7,0x66bfa9eb8ab40b14b8,0x71570d424e2708e8ab,0xdb3f7e575e2979af68,0x8abc438a141822ae8e,0x91f6bd51580162af8e,0xd14575fae2b110e2b0,0xa582859a849e363730,0x2b2967456431e2b182,0x175c2981ae6093eba6,0x3dc0ff607c82c5662c,0x6721dd089d06bdef1e,0x320a0e07fe01f203c5,0xc4c7dbe2b482b4018a,0xc55a056a21dd14f814,0x6d3c2b61aeafa2b582,0x67d856f056e1d0ebc5,0x5c014c81468d75f8ee,0xc7d7f63c57205711d1,0xb8ab063c2ce27388ee,0x2ba02998e8ae609ae6,0xf677ad158cf71e2ba8,0xee070e2860615d8775,0xf46bebc579058af00a,0xc02fa7ef71e2bd8e8a,0xd013f84f5e26f88e26,0x15f40ec2be1114e414,0x604160036d15fc15f8,0x1160c74d0eee116081,0x18b0a0b043a18b0806,0x8b120b100b0e0b0c1a,0xb1a0b180b160b141a1,0xa1d3b38b1e0b1c1a18,0x2be8e8b240b220b201,0x162816181614362bf0,0x541650164c16401638,0x161c161015fc160816,0x1d16581644163c162c,0xb2e059c58c0588]) (by decide+kernel)
def stopd8_6:=stops 40 [0x317fe9617e41e58bf,0x415e01615e01617eb,0x51fd612297eb1017eb,0x85f87e8feb03f4bf24,0xbf5950bf0cb585fac0,0xbf5938bf68b0bf5860,0xbb20b0bb5858bf5958,0xf8eb8feb075cbf59e0,0xf1131fca0c7f59bc65,0x23585f98d8feb0c6cb,0x417e1aab0bf58f0bf1,0xc7f1511fd607a97eb3,0x8908fe4723fac1fce6,0x13c8de24237]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 507 1432 [0xd22eb20d9f12432412,0xed4d2714d3a3be3938,0x1c39ff2b88df30cd36,0xc85914a09c9eeb227f,0xcfc68607d80e1566d1,0xdbfe394714756e165,0xe32cca53a2818608d,0x6694a2fce6c4aec8a5,0x14a7c5761446b26b50,0x20f3d66b88de9e46f9,0x5d76658dd338489c95,0xd2ae733ef58e57fc33,0x9585fa174491dd34ba,0x29951cae3437664eab,0xcb7c8b3a280fe15706,0xa2294a4729a2ca6cac,0x196597b93ba80ff10e,0x334ae27459a4e22f95,0xbc717c9e6a9d2b88df,0x15bed8387c8e6c8bae,0x75c6616759a5710657,0x59be689271cc90b2d9,0x8e535d128c830abd4b,0x451d5a6e9b195d1ccb,0xb9eb274d733cc2c9b9,0xac826b99c3e2772ae9,0x4b287d020213c8dccb,0x3394d9659737cc4ce7,0x71c5b8334d20c813c9,0x4d0ddacd653e62e69e,0x9dd6e331326a59d6fe,0xe710758b89e4d657e4,0xa0811ad3b39b114ba4,0x26981033d67598d937,0x5137335c513b95db3a,0xd9de5c698585c44fba,0x9f8a1e67789b2916e8,0x26ec73e8e6e2164c33,0x1ae29deee135cafb2f,0x49ff49baaff3cfcdc9,0x295c1abece26bb3bb8,0x62dc15629951ca696d,0x617e95c1893ae0ed2a,0x3399359e76ca73a1ab,0x277375bac56497aeb8,0x9d8d8d0cb4e4ce41d6,0xc48a571a184ee46938,0x529a194a52]) (by decide+kernel)
def stopd8_7:=stops 40 [0x5f86587b97e103dcbf,0x7b97e603dcbf0f7a8,0xbfac1ee5f87bce2fda,0x785f89187b97e583dc,0x7be82fc3543dcbf0f7,0xe3f88f8fe1ee1ea5f8,0xe45786e45f9e08fe65,0x305f84e45fa0e45f80,0xe45df22c5fd6e45ff2,0x7a63f9648fe7a23f90,0x8146fcc37e61fc30fe,0x985f874cc2fe6202f8,0x985fccb45fcce85f9c,0xbf0d7985fcc305f84,0x693]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 462 1591 [0x1ac9b9f95395590c9d,0x592a6bb1c20e892393,0x4a5e196b25920edf6f,0xbca64f65d5b93489fd,0xa64c8f2b729f241c3c,0x914316a9066c4caca4,0xa4e362ea719a60ca39,0x6b95e49397cfb5b2cb,0xf9419d6a72cb212766,0x871f2fc98dccbc9272,0x54642e3798e7588b22,0x11562e339519e7c8ce,0x4b1f9ca0dceabb4082,0xd2bb848a6ca5295523,0x4140ddcb1cd0c1061,0x2fa0839ab83274be8b,0x2937e93c86ed4dca5d,0x33483042022945b254,0x3e71728b25dd24c64,0xa6d3e5cf2164f94109,0x7afc8e5ccff73bf3c8,0xcba521e8a12c050651,0x560e810a1a6a20eda4,0x5afdc8b245965b4f27,0xbafca432a864eaacaa,0x3427a6cb899d0e5764,0xc5f4304fa49e58ea04,0xdad297efb0c43fe9e9,0x6174406931e6b8377d,0x64ae3eca97c2f1fe90,0x48aa27664fe395d270,0x62ac37107fd157aec,0x86c6cbd2efe1d39339,0xc9c52ba512b6608801,0x895d914a08881848ae,0x914a6865294a5294a5,0x8335c454190c8bac30,0x2d55fc754d479cd864,0x6a7cd883274959239b,0xa753e5ee432d62cddc,0xadae71dde6267d0fea,0x448f432d420e4729b2,0xd8bf48240eacb1ca10,0x8ccacaaac83f01a40c,0xe67d217822617caccc,0xd90b5483362ac9]) (by decide+kernel)
def stopd8_8:=stops 40 [0xa617f302a4bf9938bf,0x5fcc1332fc25e617f5,0x3029cbf0a1985fcc2c,0x812fc2ae617f12617f,0xbf0c9985fccdc5fcc0,0xbf98e0bf99e0bf2130,0xe1ab30bf98f0bfbd30,0x985f842cc2fe604897,0xe607a97f30274bf15f,0xfd082bc07a2bc07a2f,0xfd042dfd742ffd1c2f,0xfda7a2fc97c7f2a71f,0x1fdac47f2fd1ffd4e2,0x647d1d91fc5f47d17d,7]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 306 1743 [0xdcc20f8e5e918328ab,0xc2c8642cd64d693c4,0x728647f2cb36bbb832,0x82e32419143a76b92c,0xb9ccbc8b551d591b0c,0xb8cd4c866f533a8c93,0x8d3b2193acfaed4322,0xca76237c48a6c8328d,0x9b24f7d97022a53ce4,0x98641160a9dee5d8f3,0xaff2181971065e8b54,0xd90fbac432ad98d5cf,0x71b18b5b2193dcfa17,0xe5bceeca7e945f2310,0xd229811822a91b0822,0x46294aec11903d62ec,0xf2e2fcf122989d9b2e,0x715d2e4f9c96b22860,0x62d5f93cfa2c9dd65,0x570a86e95f82360234,0x4a6ca50ca4964c6ff6,0x4761e6ed84c46d5fda,0xd263265da811c03048,0x707e172818626dce87,0xe21a0474870c53049b,0x770da0957925f26362,0xe8123357144c51348c,0x8a6c3f02486b12f988,0x4a6c30a71362dc124c,0xe90646c82ec4db8309,0x1236]) (by decide+kernel)
def stopd8_9:=stops 40 [0xbcc846f3211ff7947f,0xa0d697e706b4bf3e31,0x4bf1ad9c5fb41ad2ff,0xf0931fc24c317e1834,0xfdf0fef8317e1839cb,0x28c7f0a30c5f864b32,0x4bf1170c5f862832fc,0xf1651fc594317e192d,0xb70c5f84a8fe18254b,0x313ea8317e19b64bf4,0xc5f866db2fd50bea8,0x18bf4c2fa60c4fa6,0x1018af1018bf0018af,0x62fc2c4317e11a18be,0x100]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 667 1827 [0x26cd0c313650e21b83,0x90cba4534924e54ea4,0x94e24629b184fa4d44,0xb95688be907e6c5d23,0xf51e45295d2f752092,0x250952d8593a1730e9,0x1ca52c387aa3c13e01,0x9b0dd93e8126020e6f,0x4a17301faa4995bd47,0xc4d28f0fa6a71a529,0x27817a4eda52d1ee87,0x8b2fa17310fa904958,0x975de1739e96a4a955,0xc083971c833652d8aa,0x8336e914b2f04fc049,0x5e0940171a510dde6b,0x5d2297debbd08a722a,0x51da2fa4e294a57791,0xdc294b955989997929,0x6b80a05082b88df367,0x9f4bacacf9bd521a78,0xf40950cf84a5564585,0xe938b9a0546d2ba752,0xaa90baf4a26865cc8a,0xfad7afa46e4e2092b7,0xf48d9453abfce5cb90,0xa51228b7eeb9aa050c,0x988b114e763114a52f,0xe7d5d18144012b3c12,0xf421938b176d991b28,0x12565d4a58e6412565,0x12c35a7674a68d73a5,0x81ca24fe7eeee81450,0x89d9dca0e51b13f9f8,0x9ba7941565f4b53689,0x3d324751295afa12bb,0xe35028c04a09d41fbb,0x262bd27a8a5f48d94b,0x2ab2ac1eeab9f19fd9,0x3809694f29522a926f,0x292ab07c655e756a0a,0xd745025c03c8a5f48b,0xed17a1294ace4554e9,0x2bf2fb26e46516544a,0x2a05203609d4f64fe4,0x17d2a3abc72f4a557e,0xd2ee99d46568a53909,0x9e79eb925689ca2dab,0xae5679fb19b39b59e5,0x49012f082b72e331f2,0x5f4a6264aa51afb281,0x84d026073f4e5b114a,0x5294a55d282ced4b95,0xdbe626e76314a5294a,0xec25379b245298ae79,0x8d2d6818b0d9ab6a14,0x8bb0c80a98e890a26e,0x96997d917939a59e72,0x5295d2ec1310339953,0xf98d49c4d988a5294a,0x22a8dacc83efc90144,0x956c55c324631904c8,0x6d18d4675042a1d747,0x9f9b59a78735514545,0x4099853395997598b9,0x7acd6a3ea88a52d1b,0x856d9462d64167d993,0x5e90609a06c34f3f26,0xd1a576da0736137572,0x9059f7e7e648da75dc,0x9a81a3abef9378e5e,0xc483a0ca7cddf5e8f4,0x412]) (by decide+kernel)
def stopd8_10:=stops 40 [0x317e1d218bf4018be,0x317e1ad17e1ba17e7,0x8c17e1aa16e10316e1,0xe2fda062fc35c317e1,0x5fd60c5f860a92fc34,0x18b17e184ccbf0970c,0xc5f860a72fc284317e,0xe18204bf0ab0c5fc40,0x8062fc324317e1b717,0xf062fc3382fc3782fc,0x225f86a862fc33c2fe,0xc57c317e10a18bf0c1,0x2c7f0c1ea5f8609d2f,0xf881bdba47f6e71fcb,0x838e5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 610 1849 [0xeb1d901d601d002361,0x842103e783de03d681,0xe7a423042284220421,0x941092100a1090108,0x7411d2130212cb07a9,0x38784076d076507460,0xe86109c109a6a68f3c,0xb25b990a210a0109e0,0x30a052820181fec70f,0x2080c787214804e4d7,0x2be42a04299eeb20d0,0xb210b010ae10ac10aa,0x2e0ac85b11c85a0d90,0x5f085e1df41c242e84,0x83d8aca0c861086008,0x5900e1bb9d1d1cc70,0x320431843118fac835,0x87748660d959443284,0x2c20201ff01e3c1e14,0xdd219cf482132fa05,0x3abc71e441d24f43f,0x9a7a1ea75202408fc4,0xd46390d210d004d82,0x66cd90d80486b01d59,0xe900e847a1249d950,0xc79f07872d8ecc0492,0xef07e321e3ed03e80a,0x6086e086d350c7fd07,0xcba814e014c0137013,0x62088356992a902bd,0x218420041e041d841b,0x1c821c421c021bc364,0xc21d821d421d021cc2,0xc843c043b96219c214,0x43e843e043d843d043,0x104408440043f843f0,0x74a3d2ae83220c3644,0x8fc80fb658788027b0,0x5b52f053c04e01ff80,0x7e42a041b84118c8d6,0x5758e4421e8e9e3a18,0x8f240edc0e96041d59,0xa07ba9014047e501c5,0x438405844304429e82,0xbcb0e981ac1ea44404,0x304e4450444913731d,0x22cc72110310182a3f,0x822348ab0709b22302,0xf8e4481e8644786223,0xd1f9c273737474d020,0x248b1122108a1880d2,0x1c0f8411281b224c2,0xcf6bbb889608953d09,0x9083803d4898089702,0x74877089b31c89a089,0x9e089d089c35a71fc0,0x89f032090cb2815108,0xd3645081f487808a00,0xc8a508a408a308a23,0x908a808a708a6036a7,0xa1dd5645586c8aa08a,0x2ce3e8968f860f643,0x420e4209487cae8152,0x6383f48ac3d21e821e,0x115a063bc1a901e0f2,0x1dc09a288103d7115c,0x101ef422c422c022bc,0x32aa057c20441ffc1f,0x421ecf48b3081908b2,0x508b41590243ac6224,0x116e1dec1916c188b,0xe822e4204c88f28117,0xcf5622f422f022ec22,0x81408000de3b889c,0x266a21f02068ca6816,0xa2816103ab88be0772,0xf4f48c008283522fcc,0xc77302ea074e265a21,0x846104609ad38fe213,0x4148c8564f40b10461,0x118a11880642304208,0x84631e915810fc10aa,0xc23282324232036463,0xe64af48cd032330232,0x4d40b194e3f903ba02,0x8243f842b04150c7d6,0xacc96816407751598e,0x40a83d9910fd220020,0xa87d2058f6218f406a,0x8cf08ce0776262af43,0x2ca047c507be08d00,0x690440840e04689925,0x6a94f6311a811a67a4,0x1b211b011ae0646b04,0x46e8191b811b611b41,0xe3f982f8eee2730d7a,0x9104103a64740b314,0x48e008df08de0d0e36,0xa6861238c238823845,0x8e31d0c8e503091c83,0x53c8e808e703348e60,0x3983646f846f0e91d2,0x23ac23a8239c2]) (by decide+kernel)
def stopd8_11:=stops 40 [0x62feb0e397e38e60bf,0x5f8010570010578e39,0xf0070bf0080bf0b100,0x32cbf0010bf01d0b,0x6b95e00c17e02a17e,0xa92bc04e2bda002bc0,0x140bf483f80485f800,0x25c017e02b17f407f0,0x945f802c5f801332fc,0xaf0110af0014e5f80,0xc06e2bc004095e1560,0x40017e1163f8008b2f,0x8c015e02f15e01c17e,0xc5f801312bc03c2bc4,3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 724 2284 [0x412d3dd244ba713292,0x816703e7172765369e,0xc2a39889cdca47fe6,0x4f24ee8a4e45139008,0x60b40452c48a191a4f,0xcf9cbd4f11734bc518,0x15522993c283b4d8ab,0xa95165cb9c9c5289ca,0x650e4e9a59869b392a,0x32fb1c8d8dc5124725,0x646274d8c9d89b6cc,0x1393b134b3459066cf,0x3848a6ca52db2b1739,0xc6c5df8322da2ecdb0,0x827ce589b9989d958b,0xf341c9528b2b37c833,0x33a02d2062f0760df,0xbb362c724f647f0830,0x40e44e414316e7172,0xc2d52c4334c20c80cf,0x63564eca58e6a9b176,0x8b93b23432c45f9c35,0xe620d06067c05a8f73,0xfe1a4694651b40cc66,0x1a021f9c5caee2189,0x83b1d446baad91c41b,0x36f22f068405acf1a1,0xf39385e844db66af43,0x16c05e6ba452ab9639,0xb38b251f662a57eaa8,0x18790b8324773b3734,0xec4db661f8a52ab97b,0x3a730e0d100b684fce,0xba2686554a2e39a77f,0x70546430f80247f2fc,0xbb2995a6fa13ec05b8,0x4b23798a9cc7ccfcab,0x9ebcf4caa5e20c8b69,0xd36775dc8bcf1b1a5,0xc8b11734efcfe7632,0x659f39074e5e3622fe,0xd9f19206a1d329b125,0x57145f9d5f97b9899a,0xc831070bff26fa8b2e,0xc59c5d9a4772ab25ec,0x946883a0356159d134,0x9719c792fbcadd41f9,0xbce2e576672273115d,0x6b005c8f460ee4d44,0x7e36202a9f89a20f06,0x893b2865362772239a,0xd3083e035a0b2e7217,0xd3b94d8b9cd887aa7c,0xcc37f38b95d943cca8,0x1a4713f0108006b805,0x31939c79e9923289d8,0xf3fc6c60e47b2ab2eb,0xc9d664e442101af239,0x1740de193a4e36327,0x33e7c64984a27c4fd,0x317250c90acc42201b,0x45cd76a4ae4bc932eb,0x7356d363cf98654f1c,0xb6108c06c405d43636,0x51fee4a49d13875151,0x26a7c93bdc85ea5b9e,0x2ec789c248eaf9c5ca,0xe5cb10f31090303640,0x22fce1bb2365ca256c,0x3017735e717348a196,0x6c505039b9f842501b,0x36528d0c64fb2cc8cc,0x36802f01b9c5c9d94,0x7b3b22ea5c9cdb084c,0xca9ce658d1ac4eecd2,0x1c8b1c79e2698c99]) (by decide+kernel)
def stopd8_12:=stops 40 [0xd52fc00a397e787f,0xa0bf001225fa2005f8,0xbc57c015e00214af01,0x190bf001ea578009d2,0x2bc2c4015e002e4bf0,0x7803857800e92bc020,0x780085780b45780e85,0x60af0150af001965,0x9b95e2b200af0090af,0x2bc0562bc0502bc00,0xf0058af002665784b8,0x3b15e02515e00284a,0x57800cf2bc005395e,0x4595e006e4af1130,0x100057800c92bc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1114 377 [0xd0c5ae3d109c06d42,0x391f61372187b506f7,0x4dd0e93e48d9e92260,0x9432c49a0495849a8,0x8e26ec27c98101c950,0x4ee4cb84c684c384c2,0xd224de00e17618d5a4,0x5d989c009bf09be09b,0x6d854d8f3dac34b06c,0x4e104e0819a310a00,0x33c4c104b584af8496,0xbb349bd09c509c409c,0x2acd88bd8c4e304e18,0xefc4e401938e137c58,0xa68656d27282724362,0x1480db9ce27384b004,0x6049681939610381a2,0xcf09ce224aa04e684e,0xe284df84db04e80ec9,0x4181b80bdce4e880e3,0xd993a613a4062f9885,0xeb84eb11349d509d42,0x9d903276034317764,0x217e24ee04ed8ec9da,0x20744713f810ac06e4,0xb191255424e824b817,0x7c0c9de09dd224db84,0xa4f10ecd2784278027,0x7003bd8d9885803742,0x393c61920a11f85b12,0x501a4f184ab0a927e7,0x27900cd17893704b93,0x709142221680dd9cfe,0x13ca47ce1978964095,0x93d213d00b93ce13cc,0x7b4764f604f584f506,0x4f784f71ce2f1272c2,0x193b0449f11d9a4f80,0xa4f9047a040f833304,0x3ec13ea4b93e813e62,0x613f413f213f013ee1,0x3fe13fc13fa13f813f,0x780650105008694001,0x83b280c27c8b085e03,0x1ce728181728148940,0xf4fb9dc5d3f6282028,0xf80a0901860310c006,0xb0a0a0a08153482006,0x3ccca0e0a0d0a0c0a0,0x284428402828280c28,0x5828542850284c2848,0x34143214303b285c28,0x943c143a1438143614,0x5f9d528842880287c8,0x250a24038ca230a220,0x82834a2704c70a260a,0xac28a8765149e28a02,0x1880df02fce5161128,0xa0a09f32336c37c82,0x434a300a2f0a2e0a2d,0x33225190eca280328c,0x27c43201bf21f9c5ca,0xca350a340a2d152084,0x33b9470146e146c73,0xcd0a3c0a3b0a3a0a39,0xf086603820380144,0x20881be8199c16c414,0x64fa04f2847f047386,0xa400a3f0a3e0a3d0d7,0x40a430a420a410a290,0x73948e44a460a450a4,0x149614940b94921490,0x628d0282cf149a1498,0x2940293c2910765271,0x542950294c29482944,0x29642960295c295829,0x7829742970296c2968,0x10d007082980297c29,0xb148a149c2a53081bb,0x7894c81dca630a620d,0x653305328ec1d517e,0xa6a0a6922694d014ce,0x497838617b9c5ca6b0,0xe0e4118ec9f16c810d,0x692e0e5360efc50612,0x8053787729b8f13e53,0x835d831614e2072e53,0x30a670a4435286c29c,0x10217579ca7422aca7,0x30b140410d8071407,0xb14d83b291023fc23a,0x1529e029dc29d829d4,0x14f66ff94f40bca79,0x380e30537c1886e03b,0x33402d98281021b80e,0x90008f608f52c37e8,0x53e853e06c49f509e6,0x29fc76523053f05158,0x8172a04e725982a00,0x28d428b8283828342a,0x54285420540112a0c,0x450544854405438543,0x854705468546054585,0x498549054885480547,0x80442030c21c00d285,0x92cc44a832ca928212,0x5c2a582a542a5089b9,0xa9939d58d595303b2a,0xb01290128e44a9a05c,0xee7172a70766953612,0x2721cfcc4390c0e405,0xa788ca9d23627d88e2,0xe0621d0550054f9cf2,0xa210aa2226954209f,0x9580a800aa31df8a73,0x43a01ca01c9085f9c,0x211f011ee586fe0503,0x22540051785078a920,0xa70aa60aa50aa40a9d,0xab39caaa0aa90aa80a,0x6d010ec072c0caac0a,0x90229e47c969719a41,0x2abc34aae0aad05f9c,0x149e2be2ac4895603b,0xad02acc97b156414ea,0x3209010f007302ad42,0x46542052802cab605c,0x4ab705e33bf38b9564,0xb2aec2ae82ae42ae03,0xc32af82af417895783,0x2b04895803b34abf39,0xbd81e9f8c43d01cd15,0x439c5cac3233b95840,0x85630ecd2b14170cac,0x1ce21cac9225640563,0x9e47d041292e2c43e0,0x29d829482944549032,0x2b282b08e72a782a14,0x3c2b382b342b302b2c,0xd10d10fc07742b402b,0x98569856904fb860ca,0x54895a81a2ec536852,0xd5bb2b5ce72b58172b,0x2022000ef00c70cffd,0x82840ce5cad81de628,0x8150c15b415b23b28d,0xdc0adb232b50766954,0x1b18bf395bc44add0a,0x1117657085700195be,0xcd1104077c17ce2e57,0xe543852a0eca1125c1,0xa0ae303fbbb341e5f9,0xae50a1b0ae40a2905b,0x517e72b9c895cc1aec,0x119b9d844201e00fff,0x57485740ecaca2c4fc,0xda818b761a22180f08,0x8575857504fc841302,0x30a9f225448544052a,0x23ce2e4d005760ecab,0x3d19dcaef0aee0aed,0xd119b98888181e2019,0x5659195e244af02c4f,0x95e815e615e413401a,0x131e1a2fce57a8add,0x5f215f015ee15ec132,0xbc4afc0afb0afa1d9,0x4501e30595fc7395fa,0xb12a28b13f653e6984,0x6539e6f3b960015fe1,0x20a210b010a2b33346,0x7e734b031d95cc44b0,0x82822300f200c886f1,0x4e0e000cd40b6c662,0xdc14c614ac13f84669,0x1568154a151614ee14,0xc2c182c142c1089598,0xcb080d111c07942c1,0x295c2c282c24e720a0,0x2c30896163b3632a30,0x3cc032413e5e32c34,0x833582db998a0c0890,0x61e161c064fe82e414,0x53c052c051b8509199,0x885880566855305468,0x9624739a57f8579058,0xc582c547658a058999,0x112]) (by decide+kernel)
def stopd8_13:=stops 40 [0x78af00e0af01e0af,0x72bc004a95e78600af,0xf4400af001aa578014,0x3215e03415e00244a,0xe57800b92bcf14015e,0xc7f27d1fc7ac7f0062,0xfc00de007f1bd1fdc7,0x264bfe81325f9c0992,0xa81325f86584c97e10,0x92feb04c97e60264bf,0x992fc2644ccbf09709,0x29c264bf941325f960,0x4bf701325f900992fc,0x1225fa20992fc35426,0x7f0ef1ff404c97e132,0x5fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 684 2839 [0x79c162e5127650c8d,0xa422af1a0716e01124,0x7072354645e32368c2,0xf40a9449d8b9432e,0xf9d38abda8ee6e6225,0x326114dd5924a8c7ac,0x19b016f0b089603d20,0x4d1af8a1c043470203,0x2902ab24d49cd44151,0x45bd197459d14dea3b,0xb87922d8cedcffc923,0x5ca9cbbcbccc1ccecb,0x85cb9e2e9d497c9cca,0x30303d4032878a52c4,0x4ad9cbb0f51622b311,0xd30d5117e77646cb94,0x4d4b9c85d7ea348ac2,0x46e7e7e113407ac065,0x91a8db9fe4eaa38ef3,0x43c729d94acbbd598c,0xb006583738bb094691,0x429d93e2de96113807,0x7077670d591aa9707c,0x797289ddc649fa999,0x1832e716f8113c07b4,0x5651177993b9a45e7b,0x1c114007b8065c07bb,0xd1d14ee32862eee314,0xc91a9b252f5c93945a,0x479cd228642e51229e,0xf8ec22880f780cc1a9,0x3b8bd8e3a073d685e9,0x9143276ec5cae53663,0x6fc114807c0579ca26,0x5c518f4ed28ae7c9f1,0x3e2145cd1ce3c93d4,0x8eae7caea5fef188a6,0xfeeb654a954f97685d,0x4c519345e7565cfaa8,0x2c32c724ee4e48d2c6,0xe403327a22e5332e97,0x98ca63685f31150303,0x17177640e5136328bd,0x6817f9c9d9a450d8ba,0xa7e31420115407cc06,0xea41ea359e85f38a07,0x6f98792ca8bda3528e,0xaecd22b134c55463c9,0x373f3115807d0579c8,0xbe0f9e2f331cbfa34f,0x6216e870c491c9c6c4,0xba248e6b9d0cad297,0xb9d0fd254b5c597b12,0xa49df481f6032349f2,0x6c683ee06418b8b62e,0x71a5889bce4e17a0ec,0xa60295ba341f803e70,0xe7876a315d27d4ed1c,0xb9c5de3a895f4ecd17,0x5555cacdd24e8bb72a,0x6c2559d28ab13491cb,0xa6f1f926f3e74a2194,0x660fc819041d22aa4e,0x297bb2895b2aa44e69,0x28b251979b1276473e,0x5107e8554ea5677293,0x11734b30cb9ed7773a,0x47579cce42511720cb,0x957967cb924eac4b52,0xb189a2fd983f83b24d,0x2ee4d9579279955676,0x3cee8f85aa40fe854e,0x3fc13b4f959907f386,0xec189a50e5e5493c90,0xa28480ff9cfcf90b9d,0xb5451b5a5182f3038b,0x44e155d246c8a52a3a,0xb460800091a184023a,0x693b6d7]) (by decide+kernel)
def stopd8_14:=stops 40 [0xc2082fd0082fc6dc7f,0xc44e2bda082bc4182f,0x91882bc4162feb082f,0xd4af15f10578878578,0x8bf882bc3bc415e203,0x415e36e20af3011057,0xb11057ef3882bd2b4,0x11d0af3820af4020af,0x2a15e19620af0820af,0xc415f58415e20c15e2,0x57882c57881332bc25,0xf2020af1014e57ca10,0x88415e1aa20af10e0a,0x3f1fc4682bc404895e,0x1cac7f1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 509 2989 [0x543d29e84046a4ec43,0x914f67b430b3976257,0x7d5b74bb30d5cd065d,0x65db85db05da85da15,0xd45dd05dc860497702,0x330b2eec2ec474d8d5,0xbd0bbc0d5450d02030,0xcbc00bbf0bba0bbe0b,0x4e41ffd30e25e086d3,0xd7493d3cbc211cbb60,0xba5e196f91ed275798,0x1456abaad2832f1064,0xbc80bc729f4f2f182f,0x602a53e72f282f240c,0x102868c3d55559d17,0x65e605e59bed06285,0x818d4a25dd05db1f6d,0xbcd031430b4d1142c0,0xbda3558d3cbcf0bce0,0x1c2f442f402f40ac6a,0xa9850d020303143808,0xf542f5031a5e985e90,0x52f642f602f5c2f582,0x3317a057945e806d3d,0xd3cbdb0bda04e41ffc,0x1ed273450f15e10409,0x10020a0cecbdd0bdc1,0x2f7c2f78dfa83df685,0x90bda3eea0cbd12bba,0x85f7ca1444082cd4bd,0x10bcd29e5f00289169,0x17c606ad3f9cbe20be,0x2daea832f34a797c8,0xbe80be70be60be50be,0xac2fa82fa4dee85130,0x32fb42fb061a8d2f,0x2fbc355dea8bee021,0xfcc2fc82fc42fbc2fc,0x2fdc2fd82fd42fd02,0x405fd019b4f2fe42fe,0xff027cbfb15e5f7826,0xfef344fb5746d3f4f2,0xb0a31dd5e5f785f494,0xff01db2f682ff451ea,0x1415e1068106026705,0xc2fa8de2870305c205,0xfec3008300430002ff,0x294fb1a8c040d300c2,0x604860406038603060,0xc0b0c040c0a15e5f80,0x607860716cc0d0c0c0,0x44b1a8c0a0c100376,0xeeec7a0cc130c120d3,0xa2660a1bbd2bc20e25,0xb810a860b0197b2182,0x69f63d18086a5fc860,0x628a81078b4d55f465,0xa30643060305030101,0xa45a60d14fe7ab2ab5,0xf8b862a1983617b817,0xe6983a18386ed40f4,0x7c3060302c57aa60f0,0x3e18421840062e7730,0x118a8bd3c33088a798,0xc30980cc250c2429e6,0xaaeab4a30a430a0309,0xaeeb42cbdd0bd313e7,0xc2329e60c860686060,0xcf98581aecc2b0c2a0,0x705f88616828b010b0,0xf217f60b8c06617861,0x78b8a2e042e6a6d517,0x2fac1710146008602,0xc830c430a82fc830c,0x61986bba7f3abcf4f3,0xd430d00c519021901e,0x30dc30d830ac303830,0xc3b0330e830e430e0,0x3c14680868d45cc3c,0xaaecc3f0c3e0330f43,0x10131043100dd283a7,0xc450c440c431c6da62,0x311c9662301174f14c,0x80e9e26248eb833120,0x14f6f8587d312]) (by decide+kernel)
def stopd8_15:=stops 40 [0xfd32c7b0b71ec2dc7f,0x46f10f1bc43c7f7311,0x70234bf0e908d2fcec,0xa5f846da2fc237a17e,0xb84697e11a60bf0811,0x7e11b38bf6811a5f86,0x97e14211a5f8468549,0x234bf8811a5f846853,0x1bb8bf08d0812fc2ac,0x4f846bc2fef04697e1,0xc4c17e16210bf4411a,0x7f0b19c5f858b42fc2,0xfe162e09f0f11fc9fc,0x63fef48fe9723fb818,0x9d8ffbd63fb9c8fe5c,3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 368 3147 [0xa4571674f84ae93883,0x4a52942571074e7789,0xa7721743a72866d391,0x3bd82577d7e874f171,0x9049c5a7274a256cc3,0x322969ca250914a1d3,0xb99fd2bf35fe54e534,0xd641aa6dbe9cf59066,0x4f3ed66864e672da12,0xe6165d2093cb5c864,0x4c7f26d0e71d6e5a66,0x1672164e20ec0d249e,0xcbccc4cb39a0e4824,0xcb0cda42fd496ca4cb,0x164a9066c4c6b0c923,0x359e73b5c1944cce12,0xf2125196790cad3626,0x65dec8c859dcce6f2f,0x177a599465fe432d4d,0x378656c5fe79fb3865,0x1675590934cdaab2e2,0xb58b4cfa6642cfac42,0x7f4ddc82cf2e979079,0x1e028d810d82678462,0x52bbad392ae20d6144,0xda628c651294a58795,0xbdedddc10e01d3ba4e,0xe6c4aeee74c3a27afe,0x6569753867774ca5cc,0x28e010e90ecf14ca53,0xc8ab12ba5a20f40716,0xd564a769d491c92cb8,0xd874e0486c4a71339d,0xa1c48e5db0687e8021,0xf1275c1933c48aeb48,0xce4697437064c]) (by decide+kernel)
def stopd8_16:=stops 40 [0xfd3346f3e11bcf847f,0xa24bf305125f842892,0xfe828927e714497ed0,0x8fe2e63f96f8fe22a3,0x2fc3a5017ee4a3f942,0x2fd05a2fd0742fce20,0xf86ba02fd0182fc220,0x401525fa09c5fb4405,0x2fd005397e14280bf,0xf401025f855a02fe22,0xfbc80bf20809f41b8b,0xe3ff41fc5ec7f40f0b,0x749763422f8ba8be93,0xe92c5f874982fce0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 437 3256 [0xa4ce534367895c1c43,0xfa7712512a937a9e4b,0x6c69c928974ea69250,0x313cf9b174d124e9ca,0x46b619c37451d021f,0x749da55dc51084107c,0x45d3c532095c69539b,0xa78904d706cee96590,0xbde8466d05c7150880,0xfa7f5be85d38aadb66,0xf19c66e1c28f011084,0x322ba4e386ad8acc83,0x4222358ba92e843897,0xe6ab768c3e401bbebf,0xb3a3d513676f8ac5ac,0x957f849d4e5176d9d3,0x9ae56bfd9dd715064e,0x246ee2da122876eb20,0xaa8df3a2ed2d7770c8,0xe9424572ce1254f4ab,0x68fe259378e5b2832,0x610800a3e044609a01,0x22b8aefa9f15775108,0xdbbb94648250b3916d,0xabcfe7a0ca12b49066,0x252baef69064220510,0x3fa5d7713940c251b4,0xb6884506b715a39b99,0x91ce095ac83e848a6f,0x32095b81d05b67d733,0x97e15add2fc167fc68,0x53f9d34cf85b39179f,0x9dfe69ff6a0ca12b4a,0x77172470a40044a13d,0xb44230420835c03379,0x95d9733a3544f8457e,0x5d389259273193594d,0xfed41936c84ad0709a,0x9fd6bd0327f23e0910,0xa3484a084906ba1d27,0x269090143679c16b06,0xc7166963b830418748,0x70dba42401bb08a37d,0xd115c08a07707ad422,0xb4e567c16884b06bb0,0x426035e0688b004523,0x57caeab8351be960d4,0xd247723532c72f512e,0xaff6727325]) (by decide+kernel)
def stopd8_17:=stops 40 [0xb1fce04d97e70774bf,0x70bf3810bf39d0bb09,0x17e70c17e72a17e196,0x17e72b17e72717ed0e,0x17673b17728e17670b,0x16e71817e73c17640e,0x9cf85fb01dd80fe718,0x2bcd047ff83b9cf85b,0x5fef68fe14a379c0a5,0x606fb03f9cb0579cb0,0x9c2fce3c2fc48ce17f,0xbf381ea5f9cd05f86a,0x705e85f8568fe15bd0,0x707f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 646 686 [0xc1ab9534d173334582,0xc68d8ae68d068c868,0x95287cccd21340cd1c,0xb9a401a3e1a3c1a3a3,0x35d71a461a441a426,0x734983494472138349,0x5100694869411349cd,0x7060588b21094e0aa,0xbee35ca0909150852,0x2c0d2b0d2a0cd60c7c,0x4d300d2f0d2e0d2d0d,0x694147bdd70ee57cd7,0xf9d483a74d311c5f78,0x282c214c1c1c34a8c,0xc734c875b9e39ae2fc,0x50d340d3315f17ac9f,0x1b34e034dcd4d360d3,0x4f034ecf1a74239a72,0xa7c1a7a38db7a60e13,0x8d6e9a821a801a7e1,0x2b35cbc45a0d350c35,0x14351057ca0c08540d,0x6a31aabe4fdae9ae35,0x2456e3733520351c36,0x1a96676c4d35284735,0x34b033a99a9a639a98,0xd7471353c473538373,0xa906a8813540b75ddc,0xaa969aa86b354c35c6,0xa99cd580d57026ab06,0x6afb8521045b081a80,0xd3564766e97e214206,0xfaca1105b95f356874,0x4d5c15f356c71a662b,0x246642a86968e35743,0x9aaa1a6819ae17e414,0xcd600ef4e6af86af0e,0x639a5c2aafb9d34d57,0x66b0869a85098690ac,0xa1408570d1d352134d,0x8afb8d3631ddf4bf30,0x27cd630d621d9a66ad,0xd6635e699aca2b3590,0x82650a999a3c38d180,0xc75b6f59a6c1a2217e,0xb359c76699b358c356,0x7a4051ad41ad21ad05,0x70806be084e0d6b037,0x97ea142c1885807260,0x60d440d3d0d370d775,0xb57cd590d6c0d758d4,0xadc339ada07589ab85,0x35c435c0d4d6f2dd39,0x4408b87fcc0346b90e,0xc1aea1ae81ae63ad8a,0x7ec170a142e12301ae,0x81aee1a6e19b018fa1,0xaac1aa01a9c1a921a8,0x61af41af21ab81af01,0xafe1afc1afa1af81af,0xd190d8135abee9b001,0xd380a18085921cd1f0,0x9a701b061b0438d630,0x200d1a0d840d631caf,0x61434482fdc2864ccd,0x9fb30051b361c36183,0x60a1a09191c291822e,0x71a9e1a9404bf80b8,0x9b1244d840d8103362,0x506abe5fc850d86166,0x39085a0d211c68d86c,0x8d850d680d640d8b0d,0x8c0d14901178fb97fe,0xcd90c7e085b06bf0d,0x898d570d510d470d3a,0x63c363836ce36340cd,0x69106cd3362c89b473,0x6404dc6c304f9ad21a,0x66918e347034a1f333,0xd5d0d3b0d344c2170d,0x44d870d820d6a0d650,0x4c6a7e09b241a19b22,0xd93227735788dad74,0xe34d960d950a200d94,0xccbfd46cc86cc06cb8,0xe0e140d800a4a08be7,0xa7819b418fe10ba0e4,0x1aa41a901a8a1a7c1,0xb361b341ac21abe1ab,0x8367474d9c0d2f3331,0x9aecdc6cf9135bc367,0xd71026b8d700d30358,0xb906b006d006b8d9a0,0xdd35fc5626b826cd86,0xc21ceba5e394487bd0,0x91c08610860070b06,0x12cb880a26091d0a25,0x39b441b420666e05fd,0xe09b4846590be1b462,0x1b501b4e1b4c1b4a3a,0x8d36a897ebad451b52,0xd1a3404b83289cf45b,0x6c206c086bad74a280,0x362c36]) (by decide+kernel)
def stopd8_18:=stops 40 [0x3e85fef7f42fd30c7f,0xe3fa67f42fcd0c7f34,0xe85fdae85def88fe99,0xbf69d0bf31d0bf0cb,0x7fd1e17e247d0bf2dd,0x40f52ffa682fc357a1,0x84b45f9988fe34a3ff,0x96b45fd6b45f98b45f,0xa8085f90b45dcab45d,0x630217e102ecbf503f,0x5c5f8c1ec60fe30217,0x860bf5c3d845c5d84,0xc4bc217e607f0860b7,0x12f1f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 481 3499 [0x9d9cd894154b2e0c9d,0x9414eabed857054676,0xb0ae0a8c42f841bace,0xb6b706268b758dbbad,0x8d8d3429c419b1339d,0x4ce93832884ee5116e,0xd5783a37d2828d75d3,0xa595dd7196c6f62729,0xcea4731f14593a6f4f,0x9a0b88e49d2b7a1710,0x46007faa433e8b8df8,0x9a1578e7788a348650,0x86403f42350a121902,0x974926939de2e88660,0xc5d10ce046c4395bf9,0x71142e672711a5c6cb,0xa1498118408e402c8,0xae824e7ae3e9d29779,0xff294a50f8ca310da3,0x2841c2490de38bb814,0x6c4067205d901201d,0x3d72d44901cc51872c,0x4182401df49e53a752,0x2d909c46917d92c941,0x85294bec9c41887fec,0x94c1c386ca7fba090,0x22aa45165e9e886e1d,0x982ed1a849e3a5265d,0x5f44378386842ee033,0xe5adbd646eeccaf6d7,0xe0e1294c1a294be2ab,0x3870509402f969976d,0xba5a29feaf028c4380,0x96a4af915c45348e51,0x11e0e94a5294be295c,0x1420c6741c2c982310,0xb97614af5ab321a01b,0x692b44c51155f24f9a,0x6304e2118c08f474a2,0xe5124211d410d22be3,0x714ccd43553455235e,0x929e8b3a229dcdcca,0xa20bc19b6e74a5294b,0x3ccfd144389a8bb604,0x738736cd2a7d974ad9,0xfa68c4390387812911,0xc3a696d94a551aa28a,0xf8510d40d8e08c8047,0xcc7c85595d2a6d35f5,0xaaed9b0924236594b6,0x946fd2bc2c2431d87a,0xbae0fc2e5032964ec6,0xa30b01a8094c870c55,0x7331dc26dd548e83f5,0x3a0e1296d94aeea5d6,0x6ae510746d4733047e,0x122b8a2ee]) (by decide+kernel)
def stopd8_19:=stops 40 [0x2085f844d12fcf6c7f,0xf0868bf842fc2084fc,0xfc32c216e685f08689,0xd6085e840a92fda042,0x858bd0858bf097085f,0x2dc284216e14210bf0,0xfc4085f840a72fc276,0x3717e10204bf0ab085,0x82fc8042fc324217e1,0x42def042fc2382fc27,0x5f841312dc23c2fef0,0x10244bf4410b70d508,0x85f842842fc204896e,0x207a97e10274bf15f0,0x2731fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 622 3656 [0x89b3769d9c8d270651,0xecacdb8989d58aa94a,0x439812a197240d3a4,0x9d879049c4b1d6a524,0x1c44177c0954cf920e,0x9d97149545248621d0,0x294534e492b9359459,0xc1b20708ca04803b0f,0x93aac8a2928248c21a,0x2e9df11b274253d967,0x8d149610ea04256152,0x654e6ef5726fab8352,0x397425f16d22d241ce,0xb9eb24ad1789525672,0xec0e240cea0bc06a12,0xe6fe7a665ba3149810,0xa5284be53656659e5c,0x84165011980904769c,0x36011b2419d818e017,0x55b945268492047584,0x52b2c95149bd4c1559,0xca4e3c46c2421d294a,0x6879ded91b7559aa91,0x6cad695506626d8ce6,0x2a2ad9781c246dbe4b,0xd64edbf4bb73360910,0xa6dd9c28a4f3c43b81,0x4a50087802451d2aa8,0xf28c9b20943c34ee2d,0xc81119c0918872b29d,0xcc8bc3974e94528843,0xd263e6efac2cf6bccc,0x9a2d29d364124c8583,0xeb45290492843d1ac9,0x331732b34b3fb33b55,0xf4d67865d41688aced,0x4a65b2149c09903645,0xb9c93548352a74d051,0x2c3dd22fd3e926cb1c,0x2650bfcbfa87db29b,0x3e324f5041ca540528,0xd48b36dceab94ab2f7,0xf610a5204cc09a216,0xcd3ff592829d2924c1,0x5b49971ad924caccc7,0xa331ff93114d979d23,0x69061d1bc8d93a45b6,0x4493843e0295013382,0x34c30a9665b6537155,0x295c21f4214ac09a01,0x31689e46dd209574e2,0xf8178814b009a41350,0xcb8ada2d5b6a296021,0x79d595c28aed3c8ce8,0xbb65748a6ca1e53f94,0x182968135026a867d0,0xa39716d452c843f82f,0x4d60cfa548d8577aa7,0xa8a5a0880052e026b0,0x799d398e8c91544e2d,0x6c52f3c136099b74bd,0xa73bf250d5a0e49485,0xf2d32e725233773c33,0xa6fd7f9236adc4a1ea,0x5303c136899a1f6c8,0xf533387252d041c92a,0x49419547255bf0f091,0x4b0b78a6208d004dc0,0x7c6141a9eb26a29742,0xdbcdbfd7242d14d458,0xbc495b65fe49fb7953,0xcb654f9330f236e095,0xb3bdbc5323d09bc092,0x5455d5be1f57514bc2,0x9c0135c37ab065591,0xe8aba24b42220414cc,0x3b8d6c8d91550ba525,0x50bf6cae914d97c4ed,0x441029a0138826c076,0x9a9f7653717144970,0xc1f85ce3a6f252d11b,0x612c234813901f626d,0x7737673eaa1af691ca,0]) (by decide+kernel)
def stopd8_20:=stops 40 [0x71fc32e717ed032cbf,0x7e8c3f461ff7cc7f70,0xbc8fe4d23f841fcb6c,0x98a85b9728de2f2378,0xd50b70a1a85bb4a85f,0x2fcc3a597f50244b7b,0xcc07397e2323f88c98,0x60bf30e9a5fa50982f,0xbf306825f8ed8fe3b6,0x3982fcc3a897ee9e60,0xd1fcc1ee97e50e3f94,0xfcc3aa97eea660bf3d,0xa60bf30eae5fa69982,0x2fda182fc35cc17e9a,0xc4e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 372 3790 [0xf44a621d6313a9c4d2,0x23512f050404a4753,0x424c03631d82f382f3,0xaf6b3da299824c4299,0xe2c797860948e86bca,0x41c2694a6922547364,0xe9dc20e8e46f1d96a7,0x9ca094a6ca23500a08,0xc1211d091b759ca0c9,0x4ce1868e0d8bd04ff0,0x3c4d9ac2d39d091ce1,0x2771d879ded84dd3b,0x2609e074d94d03846b,0x80bd408d804f23a6ca,0xb759da0914d244d8c7,0x688da04f43a6c52189,0x2a984f616dc93a1236,0x8baa964ea6cfa29b0f,0x6d0ad9165f6369cf8d,0xb248933093f526d94a,0xf94e008dc04f87b0f0,0x16192a5561c5034001,0x8a98b6ad430b9004ab,0x817201f8b01a83613f,0x10c3a783650237813e,0x1c2cd378f755b628a7,0x5b950c4c6bbae3c069,0x322aa62b4e3cb6ad4,0x2105c816d09f8d474b,0x1a836a9812185ca049,0x9b6454ea89c140050,0x3830cbd759bcb31a9c,0x69d55cb45391991081,0x5b6f517ca89d2cc7a3,0x662b658db04b89ca95,0x7a5544d9a7eb62099,0x825ed138ad36519769,0xc261d1894e0ca251b4,0x214db8985aba8544c2,0x943c826c82098784ad,0xc2c8bd167d2826d09b,0x98de265aa6c55d9322,0xb65]) (by decide+kernel)
def stopd8_21:=stops 40 [0x8c17b58c17e15260bf,0x5f981332fc25cc17f5,0xf0a1305f96305e9630,0xacc17f10c17e6029cb,0x5f98dc5f980812fc2,0xbf31e0bf2060bf0c93,0xbf30f0bfbc60bf30e0,0x2982fcc04897e1aa60,0x7e60274bf15f305f84,0xe47ea43f521fcc07a9,0xa06b95e78e3fce1fce,0xcbf689b25f86b962fd,0x5fb49c578638fed031,0xd04ccbf097685fb4ac,0xd0b17e]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 334 3845 [0xe1e2c1e2a59c69289b,0xdacf18036bbac2e9e2,0x13678701a7bb68a752,0x9b3328f0b0db3da6c2,0xdc3c643c34b4cca0b3,0xd51e341deeca29d824,0xa1e381e366a6dc25cf,0xc478f878f0ed5d71e3,0x1e461e441e421e4044,0xf270f261389e4a1e48,0x12700a6e1bcb64f280,0x9e22199417505724f7,0x5061e561e541e5253,0x9610cd14f00bda0a70,0x5c1e5a3a78d06652a7,0x9e641e621e601e5e1e,0x627998c9f4adc4bca0,0x3cd43cd087843ec757,0xc79c879c063cdc3cd8,0x3cf43cf04cf3b0f3a2,0x5f2b93d003cfc3cf8,0xd480b88e8493a0539,0x20221c1b303447005e,0x7a862a7fa0760dff22,0xf410f1211cd0c17121,0xf450f440f430f4209c,0x384e13d180f7fc8860,0x898688e003523a0e7a,0x7a587a507a487a407,0x283a6867a687a600ec,0x4bda343080489e9c1e,0xe2443019aedb131ae8,0x1a7a7849d8e850a6a6,0xa7a801431e9e901e82,0x9e9a7a907a887a78ea,0xd58179eaa267aa07a9,0x83d383d243d083d5c3,0x58222d50bcc362624f,0x5a222d50e2698f590f,0x48671aec4f5c0f5b0f,0x4f5e2228687ae88e44,0x82f702c47102871c15,0xa1a1282449400c31f,0xb81ea06ba3cc2b53ed,0x1ec41ec21ec01ebe1e,0x2634f651d3d9089ec6,0xcd58d5c7335d54f5c2,0x27b38ebb93d8d3d98,0x587b507b494f134f68,0x969234a9b13db0567b,0x9cf70027b787b707b6,1]) (by decide+kernel)
def stopd8_22:=stops 40 [0x397ed029cbf6928bf,0xe0bf20d0bf2071fda1,0xc8bf68f0af6978af68,0xfd90eed1916ec87f68,0x42477682125bb41092,0x225fa2685fb40d52fc,0x7ed136cbf69a0bf681,0x2163f885ce2fda3ad9,0xa3f99ece2ff7d6717e,0xf8e2ce2ff7de717e67,0x5fefcce2fda0fe38a3,0x5e717e15338afdfb9c,0xce2fe54e2fcb4e2fc2,0xbf0819c57c49c57853,0x2138]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 477 3953 [0x8c5134a1dd25967f32,0x9a193a3227ca6c5593,0xcd02a2508222c1644f,0x953938ae950d46724f,0x7f217a862353f424e8,0x648e5893748453a6da,0x660a20f1b35d2886d3,0x97cfb3a4281d16626e,0xa4f137d24fe7630638,0xf81e8512039465124a,0x540e280d9c11121062,0xa4abcba2510311180e,0xa1a2e6946a35df63ca,0xb36c9f7119c83dbfe4,0x898a58db20c4ee5325,0x6e2eb36559e5ae7d0a,0x1b63566e13692f98e7,0xc53a0472028a00b60b,0xa2514894a32002f896,0xea9dab52af1ac22bd5,0x656e4aea254a9e2a91,0xc5297c99c952e55656,0x5f31315c97caa946c4,0xaaff3073edd2a74572,0x16016e1b0a3cc63665,0x8c820be40a7608e605,0xbd1526d07daa25188,0xca49445337c83e3219,0xc6c6289a53250e4ead,0x6d34a3299236253260,0xd38c49e431704a64e6,0xf30c9ba6c4d2fd7d90,0x8224a38447836812c5,0x23938336dbfa9ffc94,0x32ecb72617ff89111c,0x697108044cad2298b0,0x726e9b1cf9e64e369a,0x5d25243489006d1083,0x32ccb1544d10d11aeb,0x88e08317d4753b63e6,0x8c9b765dbf5d129418,0xbcc0cd89a368625714,0xe6d1d69a5aaa363550,0x6c714c1e591829c420,0xba9abe91a7137f26bb,0xa3cb313a99dc8d1dcc,0x2e67c8e732253076d2,0x9b133a2ae26a6e918a,0xda56fa3484e6224b29,0x34fcd2b49c89111c85,0xb58d462e24d2998c6a,0x63d1469dc4f2d9ccd2,0x44d3493b2c8d]) (by decide+kernel)
def stopd8_23:=stops 40 [0xa717e1ab38bf7138bf,0x11ff44e2fe704897e8,0x25fd60a92fcccc7f28,0x1fff0fe152f0af2c15,0xf3c91fc68c7bc43de2,0xa1ac5f84bd627d3247,0xb17f12b17f5829cbf0,0xfd6dc5fd60812fc2ae,0x3e2363fd6785fdeac5,0x12fa09f7091fc25dc1,0xf8cb8ffbfa3f99a8fe,0x93fbfe3fb858fe98a3,0x1dc9247f0b31fcb099,0x1707f0c3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 476 4010 [0x626b733634f86d7473,0x87e2063f0c8841e518,0xe26e9f6e5be7e307e2,0xf20b4efe982ae269f8,0x4a6863f24089ce2b13,0x755344ff2c23a01468,0xfc224cf1f941a17a11,0xcb0fb20df13861c313,0x287828e35224c0c1cf,0xf308392a2a2e929c11,0x3a3e107e707e681673,0xec3a23a81481e89f96,0x260225c08da80cf20b,0x42ab025b42aac25b02,0x92a4be83e3ebe6a2e5,0x2027e887e80e3f3c34,0x539fa844fd308960fd,0xb21fb01fae1fac1faa,0x490e9fb81fb61fb41f,0x740c67a1c2cb823b01,0x3a8aad3322641b543f,0xe04fde29c95a79e9de,0x2931d89fc21fc01fb,0x8dac1fc638fe20477,0x582ab825b823b82268,0x992529e7ae36be5a2e,0xf983f94a73f903f308,0x5074d3fa43fa03f9c3,0x2abc226c1b5c11e00a,0xd62e3644b010c93aa7,0xc6515601aefadd0a54,0x3f92a26ced74ee1b3b,0x3fac753c5dce9cfea0,0x73bc5d15647bd3fb0,0xedafd3f543fb4673f9,0x733a5d47ef013fb8a7,0x807f7969fae58fd635,0x63f60f1fbe3a7f804b,0x4e7ecee9fe478ff11c,0xf42d3fcc3f80f0b3f6,0xc4b886f3f683fd474f,0x53f6d953fd8f4fdb1,0x8f92da3fac09fee1fd,0x7fc0ea774fe9353f70,0x9619cffa227fc844e0,0x8a0089f06d9047902,0x4b2b89ae2a8ab60972,0x27fd855b8e3fec3ecc,0xa600f3e55d0e957038,0x5d2aec228422700fd0,0x1b6c73a9fa2ce4e50,0x5d42af425d02294229,0xfe0e0f88a2e642af82,0x73ae67b6245187fe87,0x4ac008a3033ff82afc,0x9ffc1fda53bb174d8,0x4efc3d1395847bd08b,0x812ee115208f405340,0xb359f5eef0b5f15158,0x84540800013ffc70,0x46927a4aea9d002228,0x144010400c3ed0ab92,0x3e0e4020401c401840,0x945629991542012063,0x20143a5a554cef3570,0x1ec0a6c02eca78a016,0x2f01b191417e414f01,0x4af54fc1d1736158c1,0x8680607da8ff2fbd,0x46dd2efafd0a7022a,0x5d777782a2b1c31156,0x27e82a955df5fb4f13,0x10100f0ee807080696,0x101110]) (by decide+kernel)
def stopd8_24:=stops 40 [0xf0a12c5f9ef8ff7077,0xacb17f10b17e5829cb,0xc4f96dc5f960812fc2,0xc4f96785fde2c5f902,0x763f8df8fe5c23fa22,0x8ab8be20a2f8538fe5,0xde4d63f9328fe16a3f,0x23f9198de4663f8d58,0x838fe7063f9368fe31,0xed6e3fb878fee1a3f9,0x3f8e18fe27a3fb5c8f,0x65dc47857a518fede2,0x1931fc38c7f2015]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 529 4114 [0x9e823e014e805e0412,0x33e832302fd02cc82,0xe485ce056404bc8478,0x4c92961eddd53fd545,0xd18152954c7561d605,0x226cd3f14b2b387255,0xa7679d98cba720cbca,0x859dccecdd12c84ae2,0x34c24245650473a9cc,0x9497c1d2e96732667,0x1648a124ca30931967,0x7379a743925f4c49bd,0x425f822b019f817ec6,0xa69aa61ab4abfda2b3,0x2144b24eeecb4369a2,0xda3a4c97f08ce48283,0x54390b3ba3e1910859,0x8cb81e12f289800ce7,0x40a7c08fa053e017a1,0x34f5ff5173a15a0130,0xd1de01b782bbcb25cd,0xb4d15106103bacad10,0x88fe017e05c2ff86a8,0x55eaa56906fa418401,0x7aaf9a9ad28b4d3534,0xee1728b554d55955b5,0xbbe4758e6864e9de1e,0x9d3bacad33d1624001,0x8015a87a1851ab8ee8,0x6f868a800902061601,0xd1534d4ce56b045683,0x186006094e89528b4,0xe115c0dc01a2a08241,0x31308ae92234d2d15a,0xcf84ade0b12348db88,0xdc2a18242018701868,0x8db82616856c04c186,0xe36e0c3c0c9dfd931a,0x4ddbf4e742617056c9,0xdb8313083b61753b3c,0x362c544031021c314c,0xdb9530bc472b682610,0x485031400c30ee1b4,0x8983153d1091b34545,0x812180c5803102b782,0xd36244018b8136e151,0x384d9a418d0e84adf0,0x18a90063004d6be8d8,0x751b54ae00d36418d0,0x9032741c2d751b09ad,0xe09b35d095c21a6c31,0x64e95c60a9206386a,0x8f1e2b947432715c81,0x7831f35893a41c4c1,0xd42dd8691640914064,0x57244d369441908ee8,0x64e11618b761162665,0x6916610642060e46e,0xa364529174da52a4c4,0x39239a193a4124292d,0xeeeda4e4c49ea38b09,0xf4323354c29d22c40c,0x2400c7204a1f102628,0x32024ca454b048b03,0x4e2638153012300c94,0x7182a7006506aecea3,0xfa26403498f08b60c3,0x88b50c469064c0b774,0x7006585178b24b5104,0xe54d2644b1064c0624,0xd26d444c51a9a53835,0x8d2870d99560]) (by decide+kernel)
def stopd8_25:=stops 40 [0x7c6445f3371fcafc7f,0xe04095e40204bb15b1,0xf4bd1fc8ec7f0ff1fd,0x1fcc947f3d51fccac7,0x2da3fec1fcf2c7f711,0xe6723f90d04f8838fe,0x3f8a58fe47e3fb5d8f,0xa8fee263fa528fe582,0xc023f9e68fee2e3fb8,0xe3823f8728fe89c13f,0xff783d4af783f95e8f,0x63f9158fe33e3f8868,0x1138fe3e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 530 4186 [0x59a264837d123c0c9d,0xfd0ca04e283772c777,0x4ea9d264c1b9022d40,0x4f0490032900cc1c5a,0xa67265022dc1b94345,0x12440ca803344de9c4,0xc99508b806e60d1540,0x38a744c24936a70ea9,0x2658154412480cac03,0x1269749b739276b5aa,0x32e032d0de60cb0f44,0x199422f03455304940,0x979cf74b57ad62bcaa,0x1fb86332845d8534a1,0x35e6776539a477229c,0x2660348bd0832f0307,0xd0a7b45799db971a95,0x2e24776d2664f4d0c9,0xa08bb03f433101dfe4,0x80d22fc72693fa7499,0x270646e3b9344eb8b0,0xc9d27268b090d2300,0x38b0a0df71c5b8b1cd,0x749cba2c2cf4332357,0x289148c109c419c045,0xb02aa8199806884f67,0xa108c508c406e91c2a,0xba00b0f09a20b0e09,0x4b5a3f294aa7528c30,0x310b103deb83340327,0xda52e9ccf12a7759cc,0x3c532aa14e0ce020cf,0x8c601c58aae066a43b,0x4eb538c320b1109a30,0xeea973499ff4a6d3ab,0x92c067201a41159c,0x4e3d5cf96260bfa0ab,0x50231c23040fd0ce82,0xb3c6c59dd7a5569d2c,0x660465837587789833,0x91a419e0eb3962e1a4,0x35016ec53391941b,0xc60348cd0833c03126,0xc8bad50a7569d6a672,0x8932064eb3aab46cb1,0xaad3391aeb396321be,0xd3a58d046501fa19f0,0x38b1e083274b1d1cab,0x800fa19f86ba58f819,0x8d274838dbe35dda2c,0x60ab40934068001aa3,0x1a101a08695e0a2964,0xf400dd81a2ae024e0,0x613ad353c15c4d0e04,0x1a58d59276913a2868,0x5c2938750c7020d771,0xa50d20d0c0fd127403,0x95a6ae9e7a796bd549,0xb57514793e902a9429,0x4f019368d0c9d87270,0xd620eb253b6934c7a2,0xa4f2d126d6983e0d14,0x89a41806c9c1a60533,0xf025001a381a300e12,0x498e3240303830302a,0x2b1c1c83009aa224d,0x30401a40193a6ee6ac,0x7425e584d591363248,0xc1a6041dbc0283136e,0x5844d8abe06920626d,0x3773d6014a97982393,0x40d34036471b3b87d1,0x69c6b126b41580128,0xdd1a4e935e135c0ac2,8]) (by decide+kernel)
def stopd8_26:=stops 40 [0xbc7d47f6f91fdbdc7f,0x9d47f0f57857842bc2,0xf7191fcdfc7f2af1fc,0x1fc7e47f71d1fdc6c7,0xf1c3f0e1fceec7ee03,0x1f421c7f0af1f42bc7,0xd47f1631bc6ec7f087,0x3d91fc8a47f2351bc8,0xfdafc7f1fb1fd31c7f,0x47f2b51fc8c47f1391,0x3d1fc6a47fe051fc7f,0xc2247b0cd1edbf47f2,0x3cf1f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 478 4256 [0x1b26c47432c49b0083,0x418ac4094406a001b4,0x1b60f8a1b275c4d90,0xe89b228ac6094606a2,0x94a06a806a618c1a91,0x3483571db0481e0db0,0x939b7d689c21903c1b,0x61883570315940d540,0xd2959a136fa52a6936,0xc686ac064e9b2709b7,0x4b3f0212774d849b40,0x16823a1904b4008327,0x370acc094c06b201ba,0x3274838dbe274b4208,0x457499ceda45a8db8,0xe5a705891a46dc41b0,0xa8035b035a00df01ec,0x409c10db8569056804,0xc340ba20b4509c20b4,0xd50251b7192804c350,0x529b714ab72ce7ad23,0xc9f9492d417464a0ce,0xf1b7095206b8064eb4,0x1366939d6730d82d18,0xdc5749aa0a4d46dccf,0xe61b85d185a384e186,0xe0d8020c9fa67748ac,0xe807010ecf14e11a36,0x13881b162b5025501a,0x346dd8ea9870239690,0xb3a0749a5748f08542,0x8ce58528db8a57793b,0x3261c85d205a484e2,0x56b04ab036100e11d,0x2b00d8803882968b4a,0x9e8c2d4ce46cd15b01,0x6c801c6169c144c1b1,0x6ca339b70ada095a0,0x274c3a0b4f0c170adc,0x208662785e9d778b8d,0x5c6c2f461d84e5a816,0x2d44f05c193a778d38,0x95c06ce01c83b130f0,0x44c1b41e2d4870ade0,0x9c70d8c14096006d2,0x836c1de7e9cc3d0b54,0x58fcfd3c491cdb8b1c,0x14f6f27743e91cde3f,0xc80d906d8062b881b5,0x36ea7b69cc3e0b5509,0x1606d6064edbcd3a71,0xd89b7187e16ac78d8c,0x57204b1036e00e629d,0x6606de46df5396ae38,0xec3954e4e584688689,0x39611a0464db241b80,0xb80193981a46914e19,0xd6aa8adf26c3954e41,0x7273447f69c91cd0c9,0x815d012d00dc803a0a,0x87ea9c9ce0d234c1bb,0xd412d40dcc6ff35aba,0xeaa7273c23501bbc15,0xaca748d0037596aaa1,0x87689d03d0dd0d5]) (by decide+kernel)
def stopd8_27:=stops 14 [0xfccfc7f3d71fc82c7f,0x47f0db1fd2fc7f3bf1,0xc11fd29c7f2c31fc47,0xc7dc7f7011fdbfc7f4,0x33b1f]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 166 4322 [0xcd08c46a8e0dd8276d,0x15dcb40eb19e9f134b,0xd208d706f12eee15e0,0x59ed733979a13a6449,0x59cbce09d423eb8327,0x383760836ae99e24e7,0x2f3c2754b33c4bcd75,0x5e4b40ec1d16b2a21a,0x49d708d503f6d27581,0x378037705f8829afa7,0x236c1bcc3457b04b80,0x437909d26727602370,0xa670c9d808da08a691,0x790312e403b86c6a27,0xa25a672764348dd083,0xacedc51b2295b1a892,0xbace4ed1e9a25d0193,0x6d01fa1bd8dbd33923,0xde09dd22dd53a4ed84,0xc00651277c20cd2749,0xbe025d81be00778e93,0x1f437d09d278420dc2,0x45f44f1037a0]) (by decide+kernel)
def stop_d_8:=((((stopd8_0 ++ (stopd8_1 ++ stopd8_2)) ++ ((stopd8_3 ++ stopd8_4) ++ (stopd8_5 ++ stopd8_6))) ++ ((stopd8_7 ++ (stopd8_8 ++ stopd8_9)) ++ ((stopd8_10 ++ stopd8_11) ++ (stopd8_12 ++ stopd8_13)))) ++ (((stopd8_14 ++ (stopd8_15 ++ stopd8_16)) ++ ((stopd8_17 ++ stopd8_18) ++ (stopd8_19 ++ stopd8_20))) ++ ((stopd8_21 ++ (stopd8_22 ++ stopd8_23)) ++ ((stopd8_24 ++ stopd8_25) ++ (stopd8_26 ++ stopd8_27)))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 (LevelN_append stopl8_1 stopl8_2)) (LevelN_append (LevelN_append stopl8_3 stopl8_4) (LevelN_append stopl8_5 stopl8_6))) (LevelN_append (LevelN_append stopl8_7 (LevelN_append stopl8_8 stopl8_9)) (LevelN_append (LevelN_append stopl8_10 stopl8_11) (LevelN_append stopl8_12 stopl8_13)))) (LevelN_append (LevelN_append (LevelN_append stopl8_14 (LevelN_append stopl8_15 stopl8_16)) (LevelN_append (LevelN_append stopl8_17 stopl8_18) (LevelN_append stopl8_19 stopl8_20))) (LevelN_append (LevelN_append stopl8_21 (LevelN_append stopl8_22 stopl8_23)) (LevelN_append (LevelN_append stopl8_24 stopl8_25) (LevelN_append stopl8_26 stopl8_27)))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:1094=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 105 105 1094 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=1094) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0xf243f8a1fc10ff007f,0x90fe1ee3fac1fc83c7,0x61fc6b47ff43fcc1ff,0x23f801bc00fe38e3f8,0xfe11a3f881bc40fe13,0xe91fd00fe5123f8588,0x83fda1ffa0fe707f0,0x5c7f303fd41fc32c7f,0x1fc2a47f9c3fb41fc3,0xf2c3f8998fe12e3fd6,0x4a1fc2847]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1237 105 [0x4a574a9d9ca5366943,0x3294a5294a5294a529,0xa5294a095191495064,0x534a5294a5294a5294,0x5672a7294a529b294a,0x2865294a5294a5294a,0xa5294a5a767294a6cd,0x294a5294a5294a5294,0x535d0d9e483a2128a5,0x95064ce54e5294d94a,0x94a5294a52b7f92344,0x65294a5294a5294a52,0xc720ca9c99c8a6cd28,0x88a535b64c7a0caee5,0x5294a5296564aca22b,0xd914322959e9c8a536,0x294a5295d4ece46914,0xfda0e9d9c8d948e4d2,0x348a194a5bb971f664,0x294a529b42ea9d9ca5,0x741914a5294a5294a5,0x94245499379b24dd25,0xd229430767a729a452,0x84a8e5c70e9d9c8a6c,0x4547a88a60511b3b83,0xcb4e4529432e39229a,0x2e907a56a95ba22959,0x294a5294a6f06496a3,0xca5294a5294a5294a5,0x9ca8e41d3b394d9a50,0xe52714c4d317419dc8,0xa5294ac738b2698f47,0x5294a8a52e54452c48,0xb8726ca5294a66d14a,0xe69bba0c99e9ca5294,0x92a30a8f7a4b2968a6,0x4a52957e5ae58670e4,0x5294a5294a5294a529,0x8aa767229b348a194a,0x934a5294a5894a535e,0x70a7f283a767236527,0x94a527e99eb929691d,0x4a6a0cffc901450722,0x8e7a532980a8328329,0x50ca5294a5294a52d6,0x24529a354e529b234a,0x35f51dd065294a5294,0x9d9d7e485a2d28e3a7,0x6691432365348a52ba,0x339dca4e575dd9ca53,0x6a55a0ca6cd22d3b39,0x47ed0555a58a996a72,0x52c9cdbc93f46751f9,0xa29d0c8d2294a5294a,0x8392ca90fa5a2a1ca9,0xcb1dd2d393391b2279,0x6bc751154dd550515d,0xf529f4b8d165ca0c9c,0x9b2475177475d23149,0x49648a5295527332b3,0xd3914a5294d94a52c2,0xcb8d287e8a1ba452b3,0x4e53acf4e4529b22a3,0x1d2d34bd533946ca15,0xd7248d173473522d4a,0x643234a5294aaf31f3,0xb7553d5b554ece46c9,0x51e34a7563b4f50ed4,0x14374a52da6966ee40,0x12d4c7557555f51dd1,0xb5f4e053a74f853fd5,0xaa934a556956a63a8d,0x88a2968b9a3368f9a4,0x94fe4a536d67467ce4,0xe669e4a5672d394a52,0x94a5294a52e275246c,0x56ae0ac568a5294a52,0xed1066e05a88aa57aa,0xf9e5909b148052594a,0xb0767a729a55593f98,0xeca769d9c8a6914329,0x1d94a846a2eac7a86a,0x8384e3a42e937a5a29,0xcb1c20e8e5378ff72e,0x691b2b7e88a1914ee6,0x2949e63663e4bd648a,0xeb04acea8ace54e45,0x46a95aa7ba9f2ab9ac,0x6329aca81ea18a8a6a,0x8fba446923a53e980a,0xa27a8b2a3028d1a382,0x4c668668e70675e495,0xd294a5294a5294a529,0x5512d5af590d3a4194,0x6723646851fd4cf539,0xd7281c89c90651dda7,0x2ea68a369dab6ab24a,0x3517369f9a81ea28a9,0x6a4128b88506499d34,0x4e490a2ea8d6a3968f,0xe88a52a25265ee6567,0x914a5799365294a52b,0x851438933d3917c9ec,0x3929b22468b3a29a56,0x46d7fd2e9d2672a724,0x5441517549f539551f,0x91aa4a295aa722a2fa,0x99919dd937a8faa426,0x6c86432348a5294a54,0x9d61f5acd72554ece4,0xe9b53ad501523cbb56,0x83917935b24e521144,0x3559d6255ae53a1953,0xa816833054eb542554,0x296ca6029a8a7569e9,0x151eb4e94d91a56756,0xb09779bb9bd9094946,0x2563f5b4d747445294,0x69b5a78aa12a9b69d7,0x67364ada20d9d65a63,0xce46c8a6953ca50662,0x515b953a5366953864,0x53d744f0dd4ed4ebbe,0xcceecbaceb7532d4df,0xb3499c32a73b93393c,0x6af4a6ffbc57674529,0x419f2a93aa8aabfab4,0x53394e253e3503d443,0x7473521d48d52e94c5,0xdacf3cf4c97745e51b,0x45294a564a1cafcd2c,0x4191b7ed66f5b5d779,0x2a6b4b1d39d515d50d,0x252e7fe4a0a31a8c7a,0xe15e0d1dcd95393396,0xd4034419b760559e56,0xd748f5382c253594e9,0x67a722aa4d839c9929,7]) (by decide+kernel)
def stopd9_1:=stops 22 [0xac7f883f8538ffd87f,0xf8648ffb87f0811fc2,0x3fde1fdc0ffe07f203,0x3547f1311fde0fe246,0x51ff40fe1223fa21fc,0x3d47f09d1fc57c7f08,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 544 1089 [0xde2bc9aa7673650c8d,0x492d0385daac2ab44a,0x476890bab4e88371a3,0x2b7caf3699e9ca69b2,0x506d47b54c53b0ead2,0xd28f4bad3214dc53bd,0x9ccb5ccbceec91f46a,0xdc36b47adeebcca366,0xa5d6a0da8f6a98a0c8,0xcb7ccdc92346bd1547,0x7faf4281ca9d9c8d9e,0xa902a9ba3711ad2eb,0xa36294aa5e283b6ea1,0x6c8fe5c650ea48a892,0xc99c8d9432369d9d92,0x6b17ad46b85af5a8a9,0x55dd7ea85aa46ac7a8,0x972fb35724c51bd4a8,0xff6ea9d9c8d943234a,0x49748f5356395ab517,0x9da38e955a730750dd,0x56b89af6a81d5661e4,0xb2a4baa9a832371bad,0xbdda2364fd1cb45a77,0x6355e54ec7ab58ae32,0x39b4f75439526d5515,0x875281441ab14ced2d,0x2aecdfc90545051cd4,0x2864691b2d39b89279,0x4f5b0d72b5f353391b,0x53ef52b563d6357dd6,0xb6728654e5451dd4a4,0xb2bad96b99afaa8d29,0xba7eea2aa96a835ad3,0x3e8aca3ca98ca6ce9d,0x5ccd7d54477a59d992,0x52dd56d4191b95d6cb,0x3d28f5a2ad14cbd457,0xc9fe6ce492a2be8d9a,0xd35ced7dd440e6e9d9,0x45d51377555fd597d6,0x34b14be944a0906e95,0x45ea90a20e2cf4ea92,0xd33d39b6792348d1a2,0x3582d66d5b857495fa,0xa766a35a8ccd560d5e,0x28fda4d694aa5ce9a2,0x57664671678e49ba2e,0xa7673650c8d29b352e,0x639aceab74aea2bf9a,0xd6e75d3d7f1480d138,0x56350654f7ad61359c,0xd38d4f7541551b54d7,0x89ba2fe903a2a754a7,0x5d5d7f946c99cd2206,0x3506d47346dd9ed6ef,0xb71143676ae82e4d3e,0xc94b53242d13f483d1,0x82a7348a193394a69e,0x34ebbe995dffbaa022,0x40150e549144f3f55b,0x46851f948952274ec5,0x1432366d9cee48d157,0x15c5577d404594e469,0x1526523e1d591563ea,0x952cf4d553b9502544,0xc1c64eff724ad15f4a,0xb768dd3eb89aef6808,0xd5a45ea9e4ca0ca82a,0xd5e15011a24c91b294,0x2854687ab8a9daa571,0xc4daa4729c41b3bfb5,0x19c8d9432369cd94d2,0xeeaad72b96af2a808e,0xa9ce1a48ea58aa3e91,0xf3a808f19c8d9a450c,0x6eeac86b35ad82b9aa,0x5a5eaa0aa972a349d0,0x31cbbc9dce5a49e96]) (by decide+kernel)
def stop_d_9:=(stopd9_0 ++ stopd9_1)
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append stopl9_0 stopl9_1)
def stop_x_9:=toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:62=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=62) (nx:=stop_x_9) (stoph 31 105 [0x4a5294a5294a5294a5,0x5294a5294a5294a529,0x14a]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 2517080075593086192
def wit : Circuit := ⟨[⟨.or,[0,4]⟩,⟨.and,[1,3]⟩,⟨.not,[7]⟩,⟨.or,[5,3]⟩,⟨.or,[7,2]⟩,⟨.and,[9,6]⟩,⟨.or,[10,5]⟩,⟨.or,[1,0]⟩,⟨.not,[11]⟩,⟨.and,[13,12]⟩,⟨.and,[10,14]⟩,⟨.and,[8,15]⟩,⟨.or,[16,17]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 28) (p2 := 29) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129472__k13

theorem PEqualNP.Outside.V_meta_129472__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129472__k13.upper, PEqualNP.Outside.V_meta_129472__k13.lower⟩
