import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127657__k14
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
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
   if u&& !(ca||u1 d P ma) then false else
   let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
   if v&& !(cb||u1 d P mb) then false else
   let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if cz||u1 d P mz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else (u||ca||u1 d P ma)&&(v||cb||u1 d P mb)&&Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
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
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=by cases u <;> first | (simpa only [bfo,u3] using a') | exact hka rfl
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=by cases v <;> first | (simpa only [bfo,u3] using b') | exact hkb rfl
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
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
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,_,n1,nl,_,ps,nx):=c
 bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa82 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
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
     match aa8 c.2.2.2.2.2.1 i with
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
 let cs:=c.2.2.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC256 nx)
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
theorem ad0nx {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0nx q1 at h;dsimp only at h
 cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
 · rw [e2,bcf] at h
   cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
   | none=>rw [hp1] at h;cases h
   | some l=>cases hn1:aa82 (toC256 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1,hn1] at h;cases h
     | some sn=>
      rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
      have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
      have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
      rw [<-p2];apply x7 l sy
      have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
       have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
       exact hg _ (p2 ..▸nk)
      exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
 · rw [e2,bct] at h;cases h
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
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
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
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC256 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+512,ws)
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
abbrev LA:=@LevelN_append
set_option maxRecDepth 20000 in
def g_bank:List (List Nat):=[[0xfafafafafafafafa,0x3333333300000000,0x3333000033330000,0xaa00aa00aa00aa00,0x8888888888888888,0xcc00cc00cc00cc00,0xffff000000000000,0x3300330033003300,0x3333000000000000,0x3333333333330000,0xff000000ff0000,0xffccffccffccffcc,0xffff0000,0xffff00000000,0xff00ff00000000,0xfafa0000fafa0000],[0x3232323232323232,0xcccccccc00000000,0xffffccccffffcccc,0xfafafafafafa,0xccccccccffffcccc,0x4444444444444444,0xff000000ff000000,0xccccffff00000000,0xffffffffffff0000,0x44cc44cc44cc44cc,0x7700770077007700,0xfafa0000fafa,0xbb00bb00bb00bb00,0xff000000ffff0000,0xff00ff0000000000,0xc8c8fafafafafafa],[0xaa00aa00aa00aa,0xcccc0000ffff0000,0xfafafafafafa0000,0xcc00cc00cc00cc,0x33330000ffff0000,0xfafafafa00000000,0xbb33bb33aa00aa00,0xffffffffcccccccc,0x2222222222222222,0xbbbbbbbbaaaaaaaa,0xbb00bb00aa00aa00,0x5500550055005500,0xcccc0000cccc0000,0xccffccccccffcccc,0xff0000ffff0000,0xffffcccccccccccc],[0xfafafafa,0xff00ffff00000000,0xffffff00000000,0xfffff0f0f0f0f0f0,0x88888888aaaaaaaa,0x5555555500000000,0x33ff33ff00000000,0x3232323200000000,0x333300000000,0xeeeeeeeeeeeeeeee,0x33003300000000,0xccccffffcccccccc,0x3333333333003300,0xccccfefeccccfefe,0xfcfcfcfcf0f0f0f0,0xccffccffcccccccc],[0xffffcccc00000000,0xfa00fa00fa00fa,0xdd00dd00dd00dd00,0xfa00fa00fa00fa00,0xffff3333ffff0000,0xccffccff00000000,0xcc00cc00ff00ff00,0xffccccccffffcccc,0xc8c8c8c8fafafafa,0x3300330000000000,0xbb00aa00bb00aa00,0xffccccccffcccccc,0x33ff000033ff0000,0xbb33aa00bb33aa00,0xff00cc00ff00cc00,0x3333333322222222],[0xffffff00ffffff00,0xf8f8f8f8f8f8f8f8,0x5555000055550000,0x8888aaaa8888aaaa,0xa0a0a0a0a0a0a0a0,0xff33ff33ff00ff00,0xff000000000000,0xc8c8fafac8c8fafa,0xff00cc00ff00cc,0x55ff55ff00000000,0xffffccccffff0000,0x33333300000000,0xbbbbaaaaaaaaaaaa,0xf000f000f000f0,0x8888aaaaaaaaaaaa,0xffffffffff00ff00],[0xffffaaaaffffaaaa,0x32fa32fa32fa32fa,0x7777777700000000,0xf2f2f2f2f2f2f2f2,0xff00aa00ff00aa00,0x505ffff00000000,0xccccccccfefefefe,0xcccc0000cccc,0x33003300330000,0xff00ff00cc00cc,0xccff0000ccff0000,0xff00ff00cc00cc00,0xfa00fa00fafafafa,0xbbbbaaaabbbbaaaa,0xcccccccc,0xffcc0000ffff0000],[0xcc44cc44cc44cc44,0x88cc88cc88cc88cc,0xffffffffaaaaaaaa,0xffccffcccccccccc,0xddddccccddddcccc,0xaaaaaaaa00000000,0xc0c0c0c0c0c0c0c0,0xccccfefefefefefe,0x3300333300000000,0xffffaaaaaaaaaaaa,0x3232000032320000,0xfaf0faf0faf0faf0,0xff00ff00aa00aa00,0xaaaa0000aaaa,0xccffcccccccccccc,0xfffffafafafafafa],[0x3333010100000000,0xff00cc00cc00cc00,0xffaaffaaffaaffaa,0x7744774477447744,0x7777444477774444,0x5050000ffff0000,0x3232323232320000,0xfafafafa0000fafa,0xbb00aa00aa00aa00,0x5ff05ff00000000,0xf3f3f0f0f0f0f0f0,0x3300330033000000,0x32323232fafafafa,0x3333330033333300,0xfafafafaf0f0f0f0,0xcccccccc88888888],[0xa0a0a0a0a0a0a0a,0xcccccc00cccccc,0xbbbbbbbbbbbbaaaa,0xff330000ff330000,0xdddddddd00000000,0x3333ffff00000000,0x33003300ff00ff00,0xff000000ff00,0xf000f000f000f000,0xaaaa0000aaaa0000,0x88ff888888ff8888,0xff00000000000000,0xbb00bb00bb00aa00,0xffff0000cccc0000,0x3300000033000000,0x33000000330000],[0x888888888888aaaa,0xddccddccddccddcc,0xddddddddcccccccc,0x55ff44cc55ff44cc,0x55ff000055ff0000,0xffffffff33330000,0xff33ff3300000000,0xffffaaaa00000000,0xf050f050f050f050,0xff44ff44ff44ff44,0xc8c8c8c8c8c8c8c8,0xfbfbfafafafafafa,0x88ff88ff88888888,0xbb33aa00aa00aa00,0xcc00ff00cc00ff00,0xf0faf0faf0faf0fa],[0x44ff44ff00000000,0x7777777744444444,0xfafa0000fafafafa,0xfa00fafafa00fafa,0xccffccccffffcccc,0xff00ff00ff0000,0x3322332233223322,0xfafaf0f0fafaf0f0,0x3333222233332222,0xaa00aa00ff00ff00,0x1111111100000000,0xf0f0fcfcf0f0fcfc,0xff00ff00,0x4c4c4c4c4c4c4c4c,0xcccc3333ffff0000,0xffff000005050000],[0xbbbbbbbb00000000,0xffccffcc00000000,0xf0f00000f0f0,0xffff050500000000,0xccfeccfeccfeccfe,0xcccccccccccc0000,0x5555ffff00000000,0xcccccccccc00cc00,0xc0c0c0c0c0c0c0c,0xa000a000a000a0,0x44ff000055ff0000,0x33000000ffff0000,0xccff0000ffff0000,0xff330000ff000000,0xffccffccffffffcc,0xcdcd0000ffff0000],[0x7777777777770000,0xbbbbbbbb88888888,0x3232fafa0000fafa,0x55ff55ff55ff0000,0x33ff000000000000,0xfa32fa32fa32fa32,0xc8fac8fac8fac8fa,0xff33ff33cc00cc00,0xffffcc00cc00cc00,0x7777000077770000,0x33330000,0xee00ee00ee00ee00,0xff00ff00ff000000,0x55550000ffff0000,0x3333cccc3333cccc,0x33333333cccccccc],[0xfff0fff0fff0fff0,0xf030f030f030f030,0xcc00cccccc00cccc,0xf0f05050f0f05050,0x44cc44cc55ff44cc,0xcdcdffff00000000,0x7777444444444444,0x3300000033330000,0xffcccccccccccccc,0x7733773355005500,0x7700770055005500,0x3737050500000000,0x3737000005050000,0xff33ff00ff33ff00,0xffffff0000000000,0xffcc0000ffcc0000],[0xccccccccffccffcc,0xcceecceecceeccee,0xffff333300000000,0xaaaaffff00000000,0xaaaa0000ffff0000,0x7070707070707070,0xaa00bb33aa00aa00,0xfafa3232fafa0000,0xfafa000000000000,0x3232000000000000,0x3333330000000000,0x88888888aaaa8888,0xff33cc00cc00cc00,0xfac8fac8fac8fac8,0x4444444455554444,0xfeccfeccfeccfecc],[0xff00aa00aa00aa00,0xff333333ff000000,0xcc00cc00cc00ff00,0xcc88cc88cc88cc88,0xf0f0fafaf0f0fafa,0x3333333333000000,0x2222222200000000,0x2a2a2a2a2a2a2a2a,0xfeccfefefeccfefe,0xfeccfeccfefefefe,0xfffaff0000fafa,0xbbffbbffaaaaaaaa,0x3232323200003232,0xbbbbbbbbbbbb0000,0x330000ffff0000,0xcc00cc00ffffcc00],[0x33cc33cc33cc33cc,0xcc000000ffff0000,0xcccc000000000000,0xddffddffcccccccc,0xddffccccddffcccc,0x8888cccc8888cccc,0xaa00ff00aa00ff00,0xf0f0f0f0fafafafa,0xffffcc00ffffcc00,0xffffcccc33330000,0xaaaaaaaa,0xcccccccccccc,0xff00ff00ff00,0xf070f070f070f070,0xccffccccddffcccc,0x3232fafafafa],[0x88ff888888888888,0xbb33bb33bb33aa00,0x44ff55ff00000000,0xbb00bb00aa00bb00,0x6666666666666666,0x3300ffff00000000,0xff00cc00ffffcccc,0x55ff55ff44cc44cc,0xffffff00cccccc,0xff00ffffcc00cccc,0xccffffffcccccccc,0xffccffffcccccccc,0x7733550077335500,0x3737373700000000,0xcc33cc33cc00cc00,0x8888bbbb8888aaaa],[0x32320000fafa0000,0x8888bbbbaaaaaaaa,0x5ff000005ff0000,0xff33cc00ff33cc00,0xf0f03030f0f0000,0x33ff33ff33ff0000,0xff00cc00ff00ff00,0xccccffccccccffcc,0xff33ff33ff33ff00,0xeecceecceecceecc,0xff00aa00ff00aa,0xdd55dd55cc00cc00,0x5555555555550000,0xff00cc00cc00cc,0xffff3333cccc0000,0xf8f8fafaf8f8fafa],[0xcc00cc00cccccccc,0xdddd0000dddd0000,0xffff555500000000,0x3300ff003300ff00,0xccc0ccc0ccc0ccc,0xecececececececec,0xa0aaaaa0a0aaaaa,0xf0f00000f0f00000,0x88008800880088,0xff000000fffa0000,0xff00fffafffafffa,0xbb33aa0000000000,0x7700770077005500,0x3333000001010000,0xff00ff33ff00ff00,0x5ff000005050000],[0xfafafa0000fafa,0x22ff222222ff2222,0x33ffff00000000,0xff00ccffffcccc,0x33000033330000,0x3737000037370000,0x32fa32fa00000000,0x44ff000044ff0000,0xcc33cc33ff00ff00,0xcdffcdffcccccccc,0xf8f8fafafafafafa,0x88880000ffff0000,0xffff0000ff000000,0x1111111111110000,0x2222222222220000,0x33ff00000000],[0x3333000033000000,0xaa000000ffff0000,0xaa00aa00ffffaa00,0x3333222200000000,0xccffccffcc00cc00,0xfffffcfcf0f0f0f0,0xf8f8f8f8fafafafa,0xff00cc00ff000000,0xff00cc00ff0000,0xaaaaaaaaaaaa,0xbbbb0000bbbb0000,0xff00ff00aa00aa,0xf0f0f0f0f0f0000,0xffccffccff00ff00,0xcc00cccccccccc,0x3030303030303030],[0xf000f000f000f00,0xaaa0aaa0aaa0aaa,0xf0c0f0c0f0c0f0c,0xf000f0f0f000f0f0,0xf0f0f000f0f0f0,0xff550000ff550000,0xfff0ff50fff0ff50,0xff0cff0cff0cff0c,0xccccfefefafafafa,0xfa32fa32fa00fa00,0x3333fbfb0000fafa,0xccccfefe00000000,0xcccc040404040404,0xfa00fa00fa0000,0xff00050005000500,0xbb330000aa000000],[0xaa33bb33aa00aa00,0x55cc44cc55ff44cc,0xc800fafafafafafa,0xc800c800fafafafa,0xbb00bbbbaa00aaaa,0x5544444455554444,0x537053700000000,0x32003200fafafafa,0x44ff55ff44ff0000,0x5ff000000000000,0x7272727272727272,0x32320000fafafafa,0xbb00bb0088008800,0x8888bbbb88888888,0xfac8fac8fafafafa,0x7777770077777700],[0xfa000000fafa0000,0xcdcdccccffffcccc,0x5ff050500000000,0x44ff44ff44444444,0x44ff444444ff4444,0x3200320032323232,0xcc00fefacc00fefa,0x88888888bbbbaaaa,0x133013300000000,0xf8f8f8f8f8f8fafa,0x7777000000000000,0xfafac8c8fafac8c8,0xbbbb8888bbbb8888,0xfafafafac8c8c8c8,0xcc00ffff00000000,0x3232fafa3232fafa],[0x33ff000000ff0000,0x3333003300000000,0x33ff333300ff0000,0xfafafa00fafafa,0xfa00fafafafafa,0x3300330000003300,0x1133113300000000,0x55ff000000000000,0xff55ff00000000,0x3333111100000000,0x7777333355550000,0xdd55cc00dd55cc00,0xff000055ff0000,0x7777555533330000,0x33ff33ff00cc00cc,0xcc00cc00ff00cc00],[0x7777555500000000,0xf2f2f2f2f0f0f0f0,0xff33333300000000,0xffffffffff000000,0xffff00ff00000000,0xff55ff5500000000,0xff005500ff005500,0x2222333300000000,0x55005500ff00ff00,0x88888888cccccccc,0xcc00cc0000000000,0xff000000ff00ff00,0xff003300ff003300,0x30f030f030f030f0,0xc4c4c4c4c4c4c4c4,0x22aa22aa22aa22aa],[0xaaa0aaa0aaa0aaa0,0xaa0aaa0aaa0aaa0a,0xa2a0a2a0a2a0a2a,0xf0c0f0c0f0c0f0c0,0xa000a000a000a,0x5050505050505050,0xff0affaaff0affaa,0xff4cff4cff4cff4c,0xa0a0a000a0a0a0,0xaa22aa22aa22aa22,0x4444cccc4444cccc,0xa0a00000a0a0,0xff00fafafafafafa,0x3300333233323332,0x88fa88fa88fa88fa,0xbb33bb33bb330000],[0xff0000fafffafa,0x3333fafa0000fafa,0x3232000032323232,0x7777444400000000,0xfa0000fafafafa,0x55ff44cc00000000,0xfafafa00000000,0x3200323232003232,0xc800fafac800fafa,0xfa00fa00fa000000,0xff33000000000000,0xfb33fa00fb33fa00,0xc8c8fafa0000fafa,0xcdffcccccdffcccc,0xfa000000ffff0000,0xff00aa00ffffaaaa],[0xff00ffffaa00aaaa,0x3333cccc0000cccc,0x99999999aaaaaaaa,0xfefeccccfefecccc,0xfa000000fa0000,0xfefefefecccccccc,0xfa00fa00000000,0xfafafa00fafafa00,0x22220000ffff0000,0xffff444444444444,0xfafa3232fafa3232,0xcc00ffffcc00cc00,0xfa32fa3200000000,0xcc0000ffff0000,0xff33ff33ff330000,0x3333000000330000],[0xcccccc00ffffff00,0x3333ff330000ff00,0xbb33bb3300000000,0x33bb33bb00aa00aa,0x33ff22aa33ff22aa,0xff55ff00cc44cc,0xcccceeeecccceeee,0xffffcc0000000000,0xccffcc00ccffcc00,0xffffffffcc00cc00,0xffccccccff000000,0xff33ff00000000,0xcc00cc00ff00cc,0xff33ff00cc00cc,0xbbbbaaaa00000000,0xaa00aaaaaaaaaaaa],[0xffff000033330000,0xaaffaaff00000000,0x5500ff005500ff00,0xffff0000aaaa0000,0x3333000022220000,0xff00ff0055005500,0xcc000000cc000000,0xffccffcc33003300,0xff00ff000000ff00,0xcccccccc0000cccc,0xff00ff0033003300,0xaaaa000000000000,0xffffff00ff00ff00,0xcc0ccc0ccc0ccc0c,0x5f4c5f4c5f4c5f4c,0xff0aff0aff0aff0a],[0xffa0ffa0ffa0ffa0,0xff70ff70ff70ff70,0xfff0ff00fff0ff00,0xb030b030b030b030,0xa00aa000a00aa,0xa8a0a8a0a8a0a8a,0xaaaaaa00aaaaaa,0xf0303030f0303030,0x8080808080808080,0xc000c000c000c0,0xffccff00ffccff00,0xff50ff50ff50ff50,0xaa000000aa,0xaaaa0a0aaaaa0a0a,0x8833883388008800,0x44cc54fe54fe54fe],[0x40c8fafa50fafafa,0xbb88bbbb88888888,0x133010100000000,0xfeccccccfefecccc,0xfeccfefe00000000,0x7744444477774444,0x88bb88bb88bb8888,0x7744774477777744,0x7744774477444444,0xffcc050405040504,0xccfffeff0000fafa,0x3300fbfafbfafbfa,0xbb00aa00bb33aa00,0xc8fffaffc8c8fafa,0x3700050005000500,0x33bb330000aa00],[0xbb00bb33aa00aa00,0xccfffeffccccfefe,0x33323300003232,0xffcccdcccdcccdcc,0xbb00bbffaa00aaaa,0x7744774477445544,0x88bb88bb88bb88aa,0x7744774477557744,0xbb33aa00bb00aa00,0xbb00aa00ffffaa00,0xbb33bb00aa00aa00,0xffccbb00ffffaa00,0xc8c83232fafa0000,0xaa00bb00aa00bb00,0xffccffccffcceecc,0x88bb88bb88bbaaaa],[0x7733773377007700,0xbb008800bb008800,0x88888888bbbb8888,0xccccfefe0000fafa,0x7777000044440000,0x88bb88bb88888888,0xcdcdffffcccccccc,0xffccfffeffccfffe,0xffccffccfffefffe,0xfa00fafafafafafa,0x7272727272720000,0xbb00ffff00000000,0xbb000000ffff0000,0x44ff44cc44ff44cc,0x44ff44ff44cc44cc,0x44ff44ff44ff0000],[0x44ff44ff44ff4444,0xba32ba32aa00aa00,0xbb330000aa00,0xff00fffa0000fafa,0xff000000fffafafa,0x55ff44cc44cc44cc,0x44cc55ff44cc44cc,0x7733773377330000,0x7733773377335500,0xccfeccfecccccccc,0xccfeccccccfecccc,0x32fa32fa32fa0000,0xcc00cc00fefafefa,0xcc00fefafefafefa,0x5ff05ff05ff0000,0xfa32fa32fa320000],[0xc8fafafafafafa,0xccfafefafefafe,0x3200fafa3200fafa,0x88bb88bb88aa88aa,0x8888aaaabbbbaaaa,0xffffaa00ffffaa00,0xcc33ff00cc33ff00,0xccccffff33330000,0xc8c8fafa00000000,0xcccccccc33330000,0xcccc3333cccc0000,0xffffffffaa00aa00,0xffcc3300ffff0000,0xff33cc00ff00ff00,0xfb33fb33fa00fa00,0x133013301330000],[0x7700770055007700,0xbb00aa00bb00bb00,0xddffcccc00000000,0xccff88aa88aa88aa,0xffcceeccffffeeee,0xffccccccffff0000,0x33ff22aa22aa22aa,0xccffcc00cc00cc00,0x33330000cccccccc,0x999999999999aaaa,0xcc33cc33cc33ff00,0xffff7777ffff0000,0x777700000000,0x7777777777007700,0xfafafafafa00fa00,0xffff888888888888],[0x11ff11ff00000000,0xdddddd00dddddd00,0x22ff22ff22222222,0xffffbb00ffffbb00,0xffffffffbb00bb00,0x4444ffff00000000,0xbbbbbb00bbbbbb00,0xbbbbbbbbbb00bb00,0xff444444ff444444,0xaaff88ccaaff88cc,0xaaffaaff88cc88cc,0xaaffaaffaaff0000,0x3737000000000000,0xcdcd0000cdcd0000,0xcdcdcdcd00000000,0x3232323232003200],[0xbbffaaaabbffaaaa,0xccffff00000000,0xcc00ccffff00cc,0xccffff00cc00cc,0x3232fafa00000000,0x7700550077005500,0xff00ff00ff33ff00,0xff00ff00cc00ff00,0xff33ff0033330000,0xccccffffcc00ff00,0x33330000ff33ff00,0x33ff00ff33330000,0xccccffffcccc0000,0xbbbbbbbbbbaabbaa,0x8888888888aa88aa,0xc8c8c8c8c8c8fafa],[0x8888aaaa88888888,0x4444555544444444,0x1133113311330000,0xffff55ffffff0000,0x55ff00000000,0x33bb33bb00000000,0xaa0000ffff0000,0xddcc5500ddcc5500,0xccff88aaccff88aa,0x3333222233002200,0xff33bb33ff00aa00,0x33113300000000,0xccffddffcccccccc,0xcc44cc00cc44cc,0x3333333333002200,0x2222333322003300],[0x7755330077553300,0x33ff33ff22aa22aa,0xff00ff33ff00ff22,0x3333330022222200,0x3300333322002222,0xcc00cc00dd00dd00,0x7755775533003300,0xdddd5555cccc0000,0xff555555ff000000,0x55ff555500ff0000,0xffff33ffffff0000,0x33cc00cc33cc00cc,0xffcccccc00000000,0xffffffffffcccccc,0xcccccc00000000,0x33cc33cc00cc00cc],[0xcccccc0000cccc,0xccffffff00000000,0xff00cc00000000,0xbb00aa00ff00aa00,0xccffcccc00ff0000,0x3333330033330000,0xdddd0000ffff0000,0xee00ee00ff00ff00,0x7777000055550000,0xff003300ff000000,0xf0f0fafafafafafa,0x5555505050505050,0x3333cccccccccccc,0x3333330033003300,0xf2f2f2f2f2f2f0f0,0xdd00dd00dd00ff00],[0xbb00bb00bb00aa,0xeeeeeeeeffffeeee,0x2222222200002222,0xffff000000ff0000,0xffaa0000ffaa0000,0xffaaffaa00000000,0x3311331100000000,0x2233223300000000,0xaaff0000aaff0000,0xeeeecccceeeecccc,0x1111333300000000,0xbbbb3333aaaa0000,0xcccc8888cccc8888,0xcccc8888ffffaaaa,0xffcceeccffcceecc,0xcccc4444cccc4444],[0x3333bbbb0000aaaa,0xeeeeeeeecccccccc,0x44444444cccccccc,0xddddccccffffcccc,0xbbbbaaaa33330000,0x3333000077770000,0x333300002222,0xcccc0000dddd0000,0xffccffcceecceecc,0xcccccccceeeeeeee,0xcccccccc44444444,0x2222000033330000,0x33ff0000ffff0000,0xaaaaaaaaaaaa0000,0xffff3300ffff3300,0xffffffff33003300],[0x3333ffff0000cccc,0x2222000022220000,0x1111000011110000,0xcccccccc00cc00cc,0xbbbbaaaaffffaaaa,0xff000033ff0000,0xcccccc00cccccc00,0xcccc00cccccc00cc,0xcccc0000cccccccc,0x3333000033ff0000,0x333300003300,0xcccc0000ccff0000,0x5555000000000000,0xffccffccffcccccc,0x3f003f003f003f00,0x3000300030003000],[0xcf00cf00cf00cf00,0xc0f0c0f0c0f0c0f0,0xfcccfcccfcccfccc,0xc444c444c444c444,0x222a222a222a222a,0xccc0ccc0ccc0ccc0,0xa0aaa0aaa0aaa0aa,0xc0ccc0ccc0ccc0cc,0xec00ec00ec00ec,0xfc00fc00fc00fc,0xff30ff30ff30ff30,0xaa88aa88aa88aa88,0xfcfcfcfcfcfcfcfc,0xafaaafaaafaaafaa,0xff707070ff707070,0xffa000a0ffa000a0],[0x4ccc4ccc4ccc4ccc,0x4c4ccccc4c4ccccc,0x20a020a020a020a0,0xa020a020a020a020,0x2020a0a02020a0a0,0xa000a0a0a000a0a0,0x30b030b030b030b0,0xc8c0c8c0c8c0c8c,0xccee00aaccee00aa,0x2200aa002200aa,0xf0fa00aaf0fa00aa,0xb0b03030b0b03030,0xff44ffccff44ffcc,0xf0fc00ccf0fc00cc,0x888088808880888,0xaa2aaa2aaa2aaa2a],[0xff0cffccff0cffcc,0xf0505050f0505050,0x50f0505050f05050,0x30f0303030f03030,0xff88ff88ff88ff88,0xa000a000a000a000,0xa0a00000a0a00000,0x50f050f050f050f0,0xaa000000aa0000,0x5050f0f05050f0f0,0xffaaff00ffaaff00,0xffc0ffc0ffc0ffc0,0x2222aaaa2222aaaa,0x3030f0f03030f0f0,0xc0ccccc0c0ccccc,0xaa00aaaaaa00aaaa],[0xf0f04040f0f04040,0xffff4c4cffff4c4c,0xcc4ccc4ccc4ccc4c,0xf0f0f050f0f0f050,0xa200a200a200a2,0xaa000a00aa000a,0xc0caeae0c0caeae,0xb0b0b0b0b0b0b0b0,0x8c8c8c8c8c8c8c8c,0xa2a2a2a2a2a2a2a2,0x8888babafafafafa,0x7744777677447776,0x7744774477767776,0x7644767676447676,0x8dff8d8d88888888,0x7644764476767676],[0x7700777277727772,0xfa00ffffffff0000,0x88887777ffff0000,0x8888ffffffff0000,0x88fa888888fa8888,0x88fa88fa88888888,0x9999999999998888,0x6666666666664444,0xba32aa00ba32aa00,0xcdffcdcd00000000,0x32323200003232,0x32fa32fa000032fa,0x37ff050500000000,0x32fafafa0000fafa,0x33ff010500000000,0xfa32fa32c800c800],[0xfe32fe32cc00cc00,0xcd05cc00ffffcc00,0x537053705370000,0xfac8fac8fffffac8,0xfac8fac8fac80000,0xfa32fa320000fa32,0xff37050500000000,0xff33050100000000,0xfa32fafa0000fafa,0xcdff050500000000,0xc8fafafa0000fafa,0xc8fac8fac8fa0000,0xc800fa00fa00fa00,0xfb33fa00fa00fa00,0xfb33fa0000000000,0xc8fafafac8c8fafa],[0xfeccfa00fffffa00,0x32fa323200fa0000,0xc8fac8c8fafafafa,0xfeccfeccfffffecc,0xcdffcccc00000000,0xcdffcccccccccccc,0xfeccccccffffcccc,0x3200320033333200,0x3301330133010000,0xfeccfefecccccccc,0xcdffcdcdcccccccc,0xfac8fafac8c8c8c8,0xccfeccccfefefefe,0xcdffcccccdcdcccc,0xfac8c8c8fafac8c8,0xccfefefeccccfefe],[0xccccfafafafafafa,0x33330000fbfb0000,0xc8fac8fac8fafafa,0xfa32fa32fa32fa00,0xfac8fac8fac8fafa,0x32fa32fa32fa00fa,0xfeccfeccfecccccc,0xccfeccfeccfecccc,0xaa0055ffffff0000,0xaa00ffffffff0000,0xfbf3faf0faf0faf0,0xc8c8fafaf0f0f0f0,0xcc0033ffffff0000,0xcc33cc00ff33cc00,0x33ff33ff33cc00cc,0xcc33cc33cc33cc00],[0x33cc33cc33ff33cc,0x33cc33cc33cc00cc,0xf8f8fafaf8f80000,0x99990000aaaa0000,0xc0c03030f0f0000,0xff33aa00aa00aa00,0x6666666655556666,0x33cc33cc00ff33cc,0x7777333377770000,0xff00ff77ff00ff00,0x7777770000000000,0x88888800ffffff00,0x77ff777700ff0000,0x7700777700000000,0x8888bbbb00000000,0xff888888ffff8888],[0x707070707070000,0x11ff11ff11ff0000,0xee00ee00ffffee00,0xf2f2f2f2f2f2,0xf2f2f2f2f2f20000,0x3333111133330000,0xff00dd00ff0000,0x22222200ffffff00,0xddffdddd00ff0000,0xdd11dd11dd00dd00,0xdddd1111dddd0000,0xff44cc44ff44cc44,0xff44ff44cc44cc44,0xff44ff44ff440000,0xbbbbbb00000000,0xbb00bbbb00000000],[0x44ff4444ffff4444,0xff444444ffff4444,0xff44ff44ff444444,0xc8c8ffff00000000,0xc8c80000ffff0000,0x3737373737370000,0xc8c8c8c8ffffc8c8,0xc8c8ffffc8c8c8c8,0xff00ff32ff00ff32,0x3232ffff00000000,0xff32ff32ff00ff00,0x32003200000000,0xff00ff00ff32ff32,0x32320000ffff0000,0x3232320032323200,0x32fa000032fa0000],[0x537000005370000,0xfa320000fa320000,0xc8fafa00c8fafa,0xc800c8fafafafa,0xccfafe00ccfafe,0xcc00ccfafefafe,0xc8fac8fa00000000,0xc8c80000fafafafa,0xcccc0000fefefafa,0x5ff04cc05ff04cc,0xffc8fffaffc8fffa,0xfa32fa00fa32fa00,0xfac8fafafac8fafa,0x133000001330000,0x33330000fbfbfafa,0x32320000fafa],[0x5ff05ff04cc04cc,0xffc8ffc8fffafffa,0xc8c80000fafa0000,0xfa00ffff00000000,0xfa00fa00fffffa00,0xfa00fffffa00fa00,0xfaffff00000000,0xfa0000ffff0000,0x3737ffff00000000,0x5ffffff00000000,0xfa0000fafa0000,0x37370000ffff0000,0x5ff0000ffff0000,0xfa00fafa00000000,0xcccc0000fefe0000,0xfa000000fafafafa],[0xfa00fafa0000fafa,0x3232fafafafafafa,0xfafafafafafafa,0xc8c8c8c8c8c80000,0xc8c8c8c8fafac8c8,0xc8c8fafac8c8c8c8,0xeecceeccffffeecc,0x44cc44ccffff44cc,0xdd00cc00dd00cc00,0x2200333300000000,0xddffcccccccccccc,0x77ff333355ff0000,0xdd00dd00cc00cc00,0xeeccccccffffcccc,0xaa008800ffffcccc,0x77ff55ff33330000],[0x44cc55ff00000000,0xaa00bb3300000000,0xeeccaa00ffffaa00,0x3333220022002200,0xddffddffddffcccc,0x50f050f050f0000,0x2200220033332200,0x2200333322002200,0x3377337733770000,0xcc88cc88ffffcc88,0xccddccccffffcccc,0x3322332233220000,0xcc88cc88cc88ffaa,0x33bb33bb33bb0000,0xcc44cc44ffffcc44,0x22333300000000],[0xff773333ff550000,0xcceeccccffffcccc,0xaa33bb00000000,0x33bb33bb33bb00aa,0x3311331133110000,0x88cc88ccffff88cc,0xddccccccffffcccc,0x7733550000000000,0x2233223322330000,0x33ff22aa00000000,0xcc008800ffffaaaa,0x33557700000000,0xff33aa2200000000,0x33002200ffffaaaa,0xff00ff00ff33ff22,0x3300220033332222],[0xff00ff55cc00cc44,0xff00aa33ff22aa,0xff00aa00ff33aa22,0xff33bb3300000000,0xcccccccccc008800,0xff00ff00dd00cc,0xddffccffddddcccc,0x8888ccccffffcccc,0xddffccffcccccccc,0x22aa33ff00000000,0x77ff33ff55550000,0xddffccff55550000,0x77773333ffff0000,0xff33ff00aa22aa,0xff00ff33aa00aa22,0xff00cc55ff44cc],[0xff00cc00ff55cc44,0xff00cc00ff008800,0xff00cc00ff0088,0xff00cc00ff00dd00,0x3333330033332200,0xff00dd00ff00cc,0x2222220033333300,0xddffddddccffcccc,0xddffccccccffcccc,0x55ff44cc00ff00cc,0xbb33aa00ff33ff00,0x77ff555533ff0000,0xff775555ff330000,0xddff5555ccff0000,0x77775555ffff0000,0x1133111100330000],[0xff333333cc000000,0xff00cc00ffffcc00,0xfffffcf0f0f0f0f0,0x3300000033ff0000,0x33ff333333ff0000,0xff00ffffcc00cc00,0x330033ff00000000,0xbbffaaaaaaaaaaaa,0xf3fff0f0f0f0f0f0,0xf0f030f0f0f0000,0xcc33ff00000000,0xff33cc0000000000,0xcc33cc00cc33cc00,0xdd11dd11cc00cc00,0x3333cccc00000000,0xffffffff3333cccc],[0x3333cccc,0xcccc333300000000,0xdddd1111cccc0000,0xffcc3300cccc0000,0xff00ff33cc00cc00,0xff00cc33ff00cc,0xff00cc00ff33cc00,0xff33ff33ff00cc00,0xaa00aa22aaaaaaaa,0xcccc3333cccc,0x9999aaaa9999aaaa,0xf8f8fafaf0f0f0f0,0xbb00aa00ff00ff00,0xbb00aa00ff00aa,0x33330000cccc0000,0xffff3333ffffcccc],[0x33330000cccc,0xcccc000033330000,0xccffccccffff0000,0x3333cccccccc,0xdddd1111ffff0000,0xf2f2fafaf0f0fafa,0x33ff3333ffff0000,0xff333333ffff0000,0xccccccffffcccc,0xf0fcfcfcf0f0f0f0,0xcc00ccccffffcccc,0xfaf0fafaf0f0f0f0,0xfcf0fcfcf0f0f0f0,0xfcf0fcfcf0f0fcfc,0xf2f2f2f2f2f0f2f0,0xf8f8f8f8f8faf8fa],[0xf0f03030f0f0300,0xf0fafafaf0f0fafa,0xf0fcfcfcf0f0fcfc,0x5555aaaaaaaaaaaa,0xffcceecceecceecc,0xcc44cc44cc44cc,0xffff00ff00ff00,0xee00ee00ee00ff00,0xf8f8f8f8fafaf8f8,0xf2f2f2f2f0f0f2f2,0xff44ff44ff55ff44,0xf8f8fafaf8f8f8f8,0x88ff000088ff0000,0x88ff88ff00000000,0x8888ffff00000000,0xff77ff77ff00ff00],[0x77007700000000,0x88888888ffff8888,0x8888ffff88888888,0x11ff000011ff0000,0x1111ffff00000000,0x11110000ffff0000,0x22ff000022ff0000,0x22ff22ff00000000,0xdddd000000000000,0x2222ffff00000000,0xffffddddffff0000,0xdddddddddd00dd00,0xffff222222222222,0xdddddddddddd0000,0x22222222ffff2222,0x2222ffff22222222],[0xbbbb000000000000,0xbb00bb0000000000,0xbb00bb00000000,0x44440000ffff0000,0x4444ff444444ff44,0xff44ff4444444444,0x44444444ff44ff44,0x44444444ffff4444,0x4444ffff44444444,0x323200003232,0x32323232,0xfafafafa32323232,0xff050000ff050000,0xff05ff0500000000,0xc8c80000c8c80000,0xfa000000fa000000],[0xc8c8c8c800000000,0xfa00fa0000000000,0xfafa00fafafa00fa,0xfafafafa00fa00fa,0x1133000011330000,0xbb330000bb330000,0xaa00ffff00000000,0xffffaa00aa00aa00,0xaa00ffffaa00aa00,0x3377000033770000,0x3377337700000000,0xccdd0000ccdd0000,0xccddccdd00000000,0x3322332200000000,0xcc88cc88ffaaffaa,0xffeeccccffeecccc],[0x55ffff00000000,0xffeeffeecccccccc,0x550000ffff0000,0x3311000033110000,0x33bb000033bb0000,0xffddccccffddcccc,0xff55000000000000,0xaaffff00000000,0xffddffddcccccccc,0xff55cc44ff55cc44,0x33bb00aa33bb00aa,0xff55ff55cc44cc44,0xffff00aa00aa00aa,0xff55ff55ff550000,0xaa00aaffff00aa,0xaaffff00aa00aa],[0xddcc0000ddcc0000,0x2233000022330000,0xddccddcc00000000,0x7733000077330000,0x7733773300000000,0xeeffcccceeffcccc,0xaaff000000000000,0x5500ffff00000000,0xeeffeeffcccccccc,0x55000000ffff0000,0x5500ddcc5500ddcc,0xddccddcc55005500,0x55005500ddccddcc,0xffff550055005500,0x55005500ffff5500,0x5500ffff55005500],[0xbbbb333300000000,0xddccffccddccffcc,0xaaff00ff00000000,0xddddffffcccccccc,0x5544ffcc5544ffcc,0x5555ffff4444cccc,0x5555ffff5500ff00,0xaaff00ffaaaa0000,0xffccaa88ffccaa88,0xff33aa22ff33aa22,0x3333777700000000,0x33332222,0xccccdddd00000000,0x33332222ffffaaaa,0xffffaaaacccc8888,0xffffaaaa33332222],[0xffffffffff00aa00,0xff00aaffffaaaa,0xffffaaaaff00aa00,0xffffaaaa00ff00aa,0xcccc888800000000,0xffffeeeecccccccc,0xff00aa0000000000,0xff00aa00000000,0x3333bbbb00000000,0xffccddccffccddcc,0xffaaff00000000,0xffffddddcccccccc,0xff005500000000,0xffcc5544ffcc5544,0xffff5555cccc4444,0xffff5555ff005500],[0xffaaff0000aaaa,0xddddcccc00000000,0xffffffffddddcccc,0x7777333300000000,0xeeccffcceeccffcc,0x55ff00ff00000000,0x8888cccc00000000,0xeeeeffffcccccccc,0xaa88ffccaa88ffcc,0x55dd00cc55dd00cc,0xddddcccc55550000,0xaaaaffff8888cccc,0x55550000ddddcccc,0xff55ff0055550000,0xaaaaffffaa00ff00,0x55550000ff55ff00],[0x55ff00ff55550000,0x1111000033330000,0xbbbb000033330000,0xddccddccffccffcc,0xaaff000000ff0000,0x55445544ffccffcc,0x55554444ffffcccc,0x55555500ffffff00,0xaaffaaaa00ff0000,0xffccffccaa88aa88,0xff33ff33aa22aa22,0xccffccff88aa88aa,0x3333ffff2222aaaa,0xffffccccaaaa8888,0xffff3333aaaa2222,0xccccffff8888aaaa],[0xffccffccff88ff88,0x3300330077007700,0xffffccccffff8888,0x3300330022002200,0xff33ff33ff22ff22,0x33003300220022,0xffff3333ffff2222,0xffffff00aaaaaa,0xffffff00aaaaaa00,0xffff00ffaaaa00aa,0xcc00cc44cc44cc,0xffffff00ffffaa00,0xffffcccceeeecccc,0x3333000011110000,0x33330000bbbb0000,0xffccffccddccddcc],[0xff0000aaff0000,0xffffccccddddcccc,0xffccffcc55445544,0xffffcccc55554444,0x33330000bbbbaaaa,0xffffff0055555500,0xff0000aaffaaaa,0xdddd0000cccc0000,0xffffddddffffcccc,0x7777000033330000,0xeecceeccffccffcc,0x55ff000000ff0000,0xeeeeccccffffcccc,0xaa88aa88ffccffcc,0x55dd55dd00cc00cc,0xaaaa8888ffffcccc],[0x5555dddd0000cccc,0xaaaaaa00ffffff00,0x5555ff550000ff00,0x33ffffff00000000,0xffff0000cc000000,0x1155115500000000,0x33ff00cc33ff00cc,0x3300ffcc3300ffcc,0xffcc3300ffcc3300,0x33003300ffccffcc,0xffcc000000000000,0xffccffccffcc,0xffccffccffcc0000,0xffccffcc0000ffcc,0xffcc0000ffccffcc,0xffbbaaaaffbbaaaa],[0x5511551100000000,0xffcc00ccffcc00cc,0xffccffcc00cc00cc,0xffff00cc00cc00cc,0xffff330000000000,0xccff000000000000,0xffff000033000000,0xffffccffffff0000,0xffff330033003300,0xccffccffccff0000,0x33003300ffff3300,0x3300ffff33003300,0xccff00ff00000000,0xff00ff00cc000000,0xff00ff00cc0000,0x1111555500000000],[0xffccff00cccc0000,0x3333ffff3300ff00,0xcccc0000ffccff00,0xccff00ffcccc0000,0x33330000ffffcccc,0xffffffffff00cc00,0xffffccccff00cc00,0xffffcccc00ff00cc,0xff00cc0000000000,0xffccff00000000,0xff00330000000000,0xff003300000000,0xff00ffcc0000cccc,0xffff3333ff003300,0xccccff00ffcc,0xffccff0000cccc],[0xf2f2f0f0f2f2f0f0,0xbb00aa00bb00aa,0x33ff00ff00000000,0x8888aaaa00000000,0x4444555500000000,0xccff000000ff0000,0x1111000055550000,0x33000000ff000000,0xff33ff00ffffff00,0x33000000ff0000,0xcc00ff000000ff00,0x33333300ffffff00,0xccccffcc0000ff00,0xffffff00cccccc00,0xffff00ffcccc00cc,0xffffff00ffffcc00],[0xff0000ccff0000,0xff000000ffcccccc,0xffffff0033333300,0xff00ccccffcc,0xff0000ccffcccc,0xdd00dd00ff00ff00,0xbb00bb00aa00aa,0xbbbb0000aaaa0000,0xeeee0000ffff0000,0x3300000000000000,0xcc000000ff000000,0xcc00ff00ff00ff00,0x3300ff000000ff00,0xeeeeaaaaffffaaaa,0x2222aaaa0000aaaa,0xcccccccccc000000],[0x55555500000000,0xffff00ffff000000,0x333333ff00000000,0x33333300,0xccccccff00000000,0xcccccc0000000000,0xffffffcccccccccc,0xccccffcc00000000,0x3333ff3300000000,0xffffccffcccccccc,0xccffcccc00000000,0xffffffffccffcccc,0x33ff333300000000,0xaa00aaaa00000000,0x5500555500000000,0xcc00cccc00000000],[0xffffff0000ff0000,0xffcc0000cccc0000,0xff33000033330000,0xaaffaaaaffffaaaa,0xcc00cccc0000cccc,0xffffccccffffcc00,0x2222222222002200,0x1111111111001100,0xffff3333ffff3300,0xffffccccffcccccc,0xcccc0000ffcc0000,0xffffccccffffffcc,0x33330000ff330000,0xffffccccccffcccc,0xccff0000cccc0000,0xffffccffffffcccc],[0x33ff000033330000,0xffaaaaaaffffaaaa,0xaaaaaa0000aaaa,0xfafaf0f0f0f0f0f0,0xcccc888888888888,0x3333222222222222,0xff00aa00aa00aa,0xcccceeeeeeeeeeee,0xcccc444444444444,0xff00550055005500,0xddddcccccccccccc,0x8888cccccccccccc,0xf5f5f0f0f0f0f0f0,0xfcfcf0f0f0f0f0f0,0xff00330033003300,0xcccccccccccccc],[0xfff0f0f0f0f0f0f0,0xcccccc00cc00cc00,0xccccffccffccffcc,0xaaffaaaaaaaaaaaa,0xcc00cccccccccccc,0xf0fff0f0f0f0f0f0,0xffccffccffccff00,0x330033003300ff00,0xcc00cc00cccccc,0xffccffccccccffcc,0xffccccccffccffcc,0xeeee0000eeee0000,0xeeeeeeee00000000,0xffff000055550000,0xffffffffcccc0000,0xffffff00ffff0000]]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x3e3e3e3e3e3e3e3e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32]
def s1_QM:List Nat:=[1,64,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 0x1249 0x7fff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x6e6e6e6e6e6e6e6e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,32,64]
def s2_QM:List Nat:=[1,16,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 0x1249 0x7fff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0xacacacacacacacac
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[4,8,32,0x80]
def s3_QM:List Nat:=[1,2,16,64]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 0x1111 0xffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 3 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T:Nat:=0x3dec3dec3dec3dec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xaa00aa00aa00aa00,3,[1,2],false):=mkSlice (w:=9) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0x5050505050505050,3,[1,3],false):=mkSlice (w:=4) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0x3333333333333333,3,[2,3,0],false):=mkSlice (w:=0) s4_B s3_B s3_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s4_B s1_B s1_L (by decide+kernel)
theorem s4_s_4:SliceProp true s4_R s4_T (0x5555555555555555,4,[1,3,2],false):=mkSlice (w:=0) s4_B s2_B s2_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xaa00aa00aa00aa00,3,[1,2],false),(0x5050505050505050,3,[1,3],false),(0x3333333333333333,3,[2,3,0],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x5555555555555555,4,[1,3,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
 · exact s4_s_4
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def s4_QM:List Nat:=[1,2,16,0x200,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 5 5 63 10 6 64 0x41041041041041 0xfffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (11,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (65539,5))) else (65537,3)) else (1,2)) else (0,1))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_4:=s4s 10 [0x6051f1311c4ec063e6f63e2625be56c023ebfe3ebfa3e3a817722df2e]
set_option maxHeartbeats 0 in
theorem s4_l_4:LevelN true s4_T 4 s4_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s4h 2 8 [14]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide+kernel)
def s4_x_4:=toC256 s4_d_4
set_option maxHeartbeats 0 in
theorem s4_n_4:10=s4_d_4.length:=rfl
def s4_d_5:=s4s 7 [0x1311f1c3e287cb7c7c3b47e80f721e]
set_option maxHeartbeats 0 in
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nl:=10) (nx:=s4_x_4) (s4h 61 8 [0xe1ba973ed398d7567c9a4aca976b44dfdfa5a932]) s4_cfg s4_l_4 s4_n_4 rfl (by decide+kernel)
def s4_x_5:=toC256 s4_d_5
set_option maxHeartbeats 0 in
theorem s4_n_5:7=s4_d_5.length:=rfl
def s4_d_6:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_6:LevelN true s4_T 6 s4_d_6:=levelStep_fast (nl:=7) (nx:=s4_x_5) (s4h 13 8 [0x1e799ccc]) s4_cfg s4_l_5 s4_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T:Nat:=0x2e2e2e2e2e2e2e2e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,32]
def s5_QM:List Nat:=[1,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 0x1111 0xffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 3 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T:Nat:=0x2ee42ee42ee42ee4
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f,3,[3,1,0],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_4:SliceProp true s6_R s6_T (0xff00ff00ff00ff,3,[2,1,0],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xf0f0f0f0f0f0f0f,3,[3,1,0],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xff00ff00ff00ff,3,[2,1,0],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
 · exact s6_s_4
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,5,6,7,9,10,11,13],[0,1,3,4,8,12,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,32,64,0x80,0x200,0x400,0x800,0x2000]
def s6_QM:List Nat:=[1,2,8,16,0x100,0x1000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 5 5 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (11,7) else (8,7)) else (65540,6)) else (65539,5)) else (65544,4)) else (bif bt v 3 then (65541,4) else (7,4))) else (bif bt v 2 then (65537,3) else (1,3))) else (bif bt v 1 then (2,2) else (0,2)))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 6 [0x6091e131381231c1289236071d0e137f2c37d20f2c]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 8 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
def s6_x_3:=toC256 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3:6=s6_d_3.length:=rfl
def s6_d_4:=s6s 21 [0x60f1f60d1f41b1f3831f60b1f3811f1c1131232891f2e31f2e18c4e382289cdfc786442ecac7043b4ac83c784c60138708e860bb271311212b37d1d0a92e12b]
set_option maxHeartbeats 0 in
theorem s6_l_4:LevelN true s6_T 4 s6_d_4:=levelStep_fast (nl:=6) (nx:=s6_x_3) (s6h 16 8 [0x50b3f92b90b2fca5]) s6_cfg s6_l_3 s6_n_3 rfl (by decide+kernel)
def s6_x_4:=toC256 s6_d_4
set_option maxHeartbeats 0 in
theorem s6_n_4:21=s6_d_4.length:=rfl
def s6_d_5:=s6s 12 [0x2e11f0bb1f1c11f1311f8c3e287c6447c3b47e00f861f1211f0a91f]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=21) (nx:=s6_x_4) (s6h 134 8 [0x9b31f928579566fe4a142056f365b22c1de1297b3ab286bc8c42a462f94e851cf2d1cf94942312bca991288a51c57ca14710]) s6_cfg s6_l_4 s6_n_4 rfl (by decide+kernel)
def s6_x_5:=toC256 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5:12=s6_d_5.length:=rfl
def s6_d_6:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nl:=12) (nx:=s6_x_5) (s6h 6 8 [0x777777]) s6_cfg s6_l_5 s6_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T:Nat:=0xee60ee60ee60ee6
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s7_B s0_B s0_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xf000f000f000f,3,[0,1],false):=mkSlice (w:=0) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf000f000f000f,3,[0,1],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,2,5,6,7,9,10,11],[0,3,4,8,12,13,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,4,32,64,0x80,0x200,0x400,0x800]
def s7_QM:List Nat:=[1,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 2 2 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65538,2) else (65537,2)) else (0,1))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_5:=s7s 4 [0x230f8c88fc01f1211f]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s7h 3 5 [0x9fe]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide+kernel)
def s7_x_5:=toC256 s7_d_5
set_option maxHeartbeats 0 in
theorem s7_n_5:4=s7_d_5.length:=rfl
def s7_d_6:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_6:LevelN true s7_T 6 s7_d_6:=levelStep_fast (nl:=4) (nx:=s7_x_5) (s7h 13 5 [0x4444]) s7_cfg s7_l_5 s7_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T:Nat:=0x2828282828282828
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s8_B s0_B s0_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[8,32]
def s8_QM:List Nat:=[1,2,4,16,64,0x80]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 1 63 2 6 64 65 0xfff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0xe8e8e8e8e8e8e8e8
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,5,6,7],[0,1,2,4])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[8,32,64,0x80]
def s9_QM:List Nat:=[1,2,4,16]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 3 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:Nat:=0xae80ae80ae80ae8
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s10_B s0_B s0_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s10_B s8_B s8_L (by decide+kernel)
theorem s10_s_3:SliceProp true s10_R s10_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s10_B s5_B s5_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
 · exact s10_s_3
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[3,5,6,7,9,11],[0,1,2,4,8,10,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[8,32,64,0x80,0x200,0x800]
def s10_QM:List Nat:=[1,2,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 4 4 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (65542,5)) else (bif bt v 4 then (65539,5) else (12,5))) else (bif bt v 3 then (bif bt v 4 then (11,5) else (7,5)) else (1,4))) else (bif bt v 2 then (65544,3) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (2,3)) else (0,2)))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_2:=s10s 2 [0x163850bb3041d0bb21]
set_option maxHeartbeats 0 in
theorem s10_l_2:LevelN true s10_T 2 s10_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 7 [0]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide+kernel)
def s10_x_2:=toC256 s10_d_2
set_option maxHeartbeats 0 in
theorem s10_n_2:2=s10_d_2.length:=rfl
def s10_d_3:=s10s 12 [0x58e14b0b17285d98963870bb313851e2e50bb232c2421766224217700c8b20f92960a90bb3141d1d6111d28b1212c]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=2) (nx:=s10_x_2) (s10h 4 7 [0xe5e]) s10_cfg s10_l_2 s10_n_2 rfl (by decide+kernel)
def s10_x_3:=toC256 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3:12=s10_d_3.length:=rfl
def s10_d_4:=s10s 29 [0xf960bb276151f6131f0bb804e2a23e2be3e242176563822425658484b44860171c48fa0f8f85485d958e085495960a92d1931f4211f28b1d28b0a92d0a91212e,0x1c18f8e085d939c08f962e52d2c70e5a582ec94b30b969728f9c38]
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=12) (nx:=s10_x_3) (s10h 48 7 [0x4244443522a404822891c101398de0c06a10b2be]) s10_cfg s10_l_3 s10_n_3 rfl (by decide+kernel)
def s10_x_4:=toC256 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4:29=s10_d_4.length:=rfl
def s10_d_5:=s10s 10 [0xbb1f1c11f8c3a5874b0f96f8fb0c8fc01f1211f0a91f]
set_option maxHeartbeats 0 in
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nl:=29) (nx:=s10_x_4) (s10h 86 7 [0x254c9c3e4abc498b6c0e304045fb4937dc331d3118a270c53fc572e7816331607c5394ed85ab28bd56535]) s10_cfg s10_l_4 s10_n_4 rfl (by decide+kernel)
def s10_x_5:=toC256 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5:10=s10_d_5.length:=rfl
def s10_d_6:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_6:LevelN true s10_T 6 s10_d_6:=levelStep_fast (nl:=10) (nx:=s10_x_5) (s10h 8 7 [0x14b685]) s10_cfg s10_l_5 s10_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T:Nat:=0xbcbcbcbcbcbcbcbc
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s11_B s0_B s0_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,16,32,0x80]
def s11_QM:List Nat:=[1,2,64]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 0x1249 0x7fff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in3 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0xacc0acc0acc0acc0
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s12_B s8_B s8_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s12_B s9_B s9_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s12_B s3_B s3_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s12_B s3_B s3_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
 · exact s12_s_4
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[6,7,10,11,13,15],[0,1,2,3,4,5,8,9,12,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[64,0x80,0x400,0x800,0x2000,0x8000]
def s12_QM:List Nat:=[1,2,4,8,16,32,0x100,0x200,0x1000,0x4000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 5 5 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (2,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x2891d]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 8 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
def s12_x_3:=toC256 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3:1=s12_d_3.length:=rfl
def s12_d_4:=s12s 1 [0x1311f]
set_option maxHeartbeats 0 in
theorem s12_l_4:LevelN true s12_T 4 s12_d_4:=levelStep_fast (nl:=1) (nx:=s12_x_3) (s12h 4 8 [0xba]) s12_cfg s12_l_3 s12_n_3 rfl (by decide+kernel)
def s12_x_4:=toC256 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4:1=s12_d_4.length:=rfl
def s12_d_5:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nl:=1) (nx:=s12_x_4) (s12h 8 8 [0x1eb82]) s12_cfg s12_l_4 s12_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T:Nat:=0xace0ace0ace0ace0
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s13_B s8_B s8_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s13_B s11_B s11_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[32,64,0x80,0x400,0x800,0x2000,0x8000]
def s13_QM:List Nat:=[1,2,4,8,16,0x100,0x200,0x1000,0x4000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 2 [0x61b1e2891d]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 7 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
def s13_x_3:=toC256 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3:2=s13_d_3.length:=rfl
def s13_d_4:=s13s 3 [0x2e11f1311f38b1e]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=2) (nx:=s13_x_3) (s13h 1 7 [0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide+kernel)
def s13_x_4:=toC256 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4:3=s13_d_4.length:=rfl
def s13_d_5:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nl:=3) (nx:=s13_x_4) (s13h 3 7 [0xbe]) s13_cfg s13_l_4 s13_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T:Nat:=0xaea0aea0aea0aea
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
def s14_Z:List SliceD:=[]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=fun _ h=>by cases h
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide+kernel)
def s14_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s14_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 3 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0xae8ea600ae8ea60
def s15_R:List Nat:=[0,1,2,3,4]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xf0000000f0,3,[0,1],false):=mkSlice (w:=4) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0x2222000022220000,3,[2,3],false):=mkSlice (w:=17) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0x8080808080808080,3,[3,4],false):=mkSlice (w:=7) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_4:SliceProp true s15_R s15_T (0xf000f000f000f0,4,[4,0,1],false):=mkSlice (w:=4) s15_B s11_B s11_L (by decide+kernel)
theorem s15_s_5:SliceProp true s15_R s15_T (0xff00ff00ff00ff,6,[4,2,0,1],false):=mkSlice (w:=0) s15_B s12_B s12_L (by decide+kernel)
theorem s15_s_6:SliceProp true s15_R s15_T (0xffff0000ffff,6,[3,2,0,1],false):=mkSlice (w:=0) s15_B s13_B s13_L (by decide+kernel)
theorem s15_s_7:SliceProp true s15_R s15_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s15_B s5_B s5_L (by decide+kernel)
theorem s15_s_8:SliceProp true s15_R s15_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_9:SliceProp true s15_R s15_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_10:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,7,[1,3,4,2],false):=mkSlice (w:=1) s15_B s4_B s4_L (by decide+kernel)
theorem s15_s_11:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false):=mkSlice (w:=4) s15_B s7_B s7_L (by decide+kernel)
theorem s15_s_12:SliceProp true s15_R s15_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s15_B s6_B s6_L (by decide+kernel)
theorem s15_s_13:SliceProp true s15_R s15_T (0xaa00aa00aa00aa,3,[4,2,1],false):=mkSlice (w:=1) s15_B s3_B s3_L (by decide+kernel)
theorem s15_s_14:SliceProp true s15_R s15_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s15_B s10_B s10_L (by decide+kernel)
theorem s15_s_15:SliceProp true s15_R s15_T (0xcc00cc00cc00cc,3,[4,2,0],false):=mkSlice (w:=2) s15_B s3_B s3_L (by decide+kernel)
theorem s15_s_16:SliceProp true s15_R s15_T (0xcccc0000cccc,3,[3,2,0],false):=mkSlice (w:=2) s15_B s3_B s3_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xf0000000f0,3,[0,1],false),(0x2222000022220000,3,[2,3],false),(0x8080808080808080,3,[3,4],false),(0x2222222222222222,4,[2,3,4],false),(0xf000f000f000f0,4,[4,0,1],false),(0xff00ff00ff00ff,6,[4,2,0,1],false),(0xffff0000ffff,6,[3,2,0,1],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,3,4,2],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0xaa00aa00aa00aa,3,[4,2,1],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0xcc00cc00cc00cc,3,[4,2,0],false),(0xcccc0000cccc,3,[3,2,0],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
 · exact s15_s_3
 · exact s15_s_4
 · exact s15_s_5
 · exact s15_s_6
 · exact s15_s_7
 · exact s15_s_8
 · exact s15_s_9
 · exact s15_s_10
 · exact s15_s_11
 · exact s15_s_12
 · exact s15_s_13
 · exact s15_s_14
 · exact s15_s_15
 · exact s15_s_16
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(10,[(3,1,3)]),(11,[(2,0,2)]),(14,[]),(6,[(3,0,2)]),(12,[(2,0,2)]),(10,[(3,1,2)]),(10,[(0,1,3)]),(14,[(2,0,3)]),(15,[]),(11,[(2,1,2)]),(10,[(0,1,2)]),(5,[(0,2,3)]),(12,[(0,1,2)]),(10,[(0,2,3)]),(12,[(0,0,2)]),(12,[(3,2,3)]),(6,[(0,2,3)]),(14,[(2,1,3)]),(10,[(2,0,1)]),(12,[(0,1,3)]),(12,[(2,1,2)]),(12,[(0,2,3)]),(10,[(0,1,2),(3,4,3)]),(14,[(0,0,2)]),(5,[(0,2,3),(3,4,1)]),(10,[(3,1,2),(0,4,3)]),(14,[(2,2,3)]),(14,[(0,0,2),(2,4,3)]),(12,[(0,0,3)]),(16,[]),(14,[(2,0,3),(3,4,2)]),(12,[(2,0,3)]),(14,[(2,0,3),(1,4,2)]),(12,[(2,0,2),(3,4,1)]),(14,[(2,2,3),(2,0,3)]),(11,[(2,0,3)]),(12,[(0,2,3),(3,4,1)]),(12,[(0,2,3),(3,4,0)]),(6,[(0,2,3),(3,4,1)]),(12,[(3,2,3),(3,4,0)]),(12,[(0,2,3),(2,0,2)]),(12,[(0,2,3),(2,0,4),(3,5,1)]),(10,[(2,0,1),(3,1,3)]),(14,[(3,1,2)]),(14,[(2,0,2)]),(14,[(2,2,3),(0,0,2)]),(12,[(3,2,3),(3,4,1)]),(12,[(0,1,3),(3,4,0)]),(14,[(2,0,3),(2,0,2)]),(10,[(0,2,3),(1,4,1)]),(12,[(0,1,2),(3,4,0)]),(10,[(3,1,2),(3,4,3)])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[5,6,9,11,13,14,15,19,21,22,23,25,27],[0,1,2,3,4,7,8,10,12,16,17,18,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[32,64,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s15_QM:List Nat:=[1,2,4,8,16,0x80,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 66 66 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (113,10) else (111,10)) else (65543,9)) else (bif bt v 8 then (125,9) else (115,9))) else (65540,7)) else (bif bt v 6 then (19,7) else (18,7))) else (bif bt v 5 then (bif bt v 6 then (16,7) else (15,7)) else (bif bt v 6 then (14,7) else (13,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (11,7) else (10,7)) else (bif bt v 6 then (5,7) else (3,7))) else (bif bt v 5 then (65544,6) else (65541,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65536,6) else (12,6)) else (bif bt v 5 then (9,6) else (8,6))) else (bif bt v 4 then (65539,5) else (65538,5)))) else (bif bt v 2 then (bif bt v 3 then (65537,4) else (2,4)) else (65542,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s15s:=Packed.states g_in5 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_5:=s15s 10 [0x23b2e32d9c6946c03b0a88e196c54470e01cc48e00c99d587e015c8ec4c601ccb9c7acb6c3a3f4235857]
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s15h 3 69 [32]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide+kernel)
def s15_x_5:=toC256 s15_d_5
set_option maxHeartbeats 0 in
theorem s15_n_5:10=s15_d_5.length:=rfl
abbrev s15L6:=LevelN true s15_T 6
theorem s15g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s15_T 5 66 66 10 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s15_PM s15_QM s15_C16 s15_K16 s15_t.perms s15_x_5 Wp hs=true):s15L6 Wp:=levelStep_fast (nl:=10) (nx:=s15_x_5) hs s15_cfg s15_l_5 s15_n_5 rfl h
def s15d6_0:=s15s 40 [0x44bec523f6271fb128fc2a588cba2a23265b1510a91933d854b10974e3c7e5ce20be20ba4be84a20be4763b23b1f8f5942fac1eb2f9478f596c4c47acb68463f,0x3b8a885dc0398a8c68077590064ceec5a3f13180522771512912f91dc02d91dc02f9c9c02f0e1862ba13b22ea138fc2a58acbe1525d25b0a91232e9c88fc2a4e,0x20f805e1510bb2d8a8c62f8a8b1797c544a40]
set_option maxHeartbeats 0 in
theorem s15l6_0:s15L6 s15d6_0:=s15g6 (s15h 166 69 [0x158f9b42a46e98b8bf1be8c3a491c405861b2a5bc83790c971319463200720ef38a64e1b3c451b53c6202066f543b9d3442396f0f070c70f3140e10514d8506e,0x64a31b6e1b0299344dcb69ca2001d57914b18807160b]) (by decide+kernel)
def s15d6_1:=s15s 30 [0x765f2e363d2fb1d8fc70c2ecb68563f1c342b2f9c985d97d8e47ec6e3f2e780572e98057123805528d805e4291fb1a8fd8cc7ec623f1c380571c3805f37b8057,0x3238fd9147e85e2465d42f1fb218fd0b4e44bec823f28d4292f9c68fce34a34bec7e1]
set_option maxHeartbeats 0 in
theorem s15l6_1:s15L6 s15d6_1:=s15g6 (s15h 134 76 [0x142a2a86fde631b298da82c90c238d8376f5d1a188636032526846846c9864e3444c6160d137841bcc7998396cc961b9914c550d9552de382a3211e6c36716f2,0xfc487b940cb79f2]) (by decide+kernel)
def s15_d_6:=(s15d6_0++s15d6_1)
theorem s15_l_6:s15L6 s15_d_6:=(LA s15l6_0 s15l6_1)
def s15_x_6:=toC256 s15_d_6
set_option maxHeartbeats 0 in
theorem s15_n_6:70=s15_d_6.length:=by decide+kernel
abbrev s15L7:=LevelN true s15_T 7
theorem s15g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s15_T 6 66 66 70 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s15_PM s15_QM s15_C16 s15_K16 s15_t.perms s15_x_6 Wp hs=true):s15L7 Wp:=levelStep_fast (nl:=70) (nx:=s15_x_6) hs s15_cfg s15_l_6 s15_n_6 rfl h
def s15d7_0:=s15s 40 [0x2a4be15318be282a4be1da1525b0a964d2f8c98fc2a464cbe8423f0a964b2f8bd8fc4142fac105f28f105f101765f131105f0ed105d2911fb248fc7ac7e8623f,0x8d00be2a015c3b6017cbae017e032897c5447e2a300bf0064cbe1c23f0e1805f805225f0c50ae182ecae1a315c3b4317d93c7ec87ac87e15250beb02a4bf60]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s15l7_0:s15L7 s15d7_0:=s15g7 (s15h 627 69 [0xac088380c8159d5e452f9040839040bc9dc2e362c472a88bcbf169b5554639053bce051c5855e42214520791c8daaf2d88b3d3c2bea56ad8b491b6ce441b10c8,0x617bf342419a50be7e5029a41e30429290a42828989716d3f3759b1297e42a8e8ec0a41f821f934208fcfc8b60192d2b8c36a3a846c528b0846d76044c4ee294,0x18a4a78f9a4111880c50f80c887e6617a48320194c850522619d182f42018f4cc8b66545210deb9aa9a8a63be968a313b42a8f485a682c3d26327e6908c521b9,0x2fa622dc9f0daf88efa24a70fc5f112790d56e5f35c6c450993e1be31cd3e5332b8212247c8ba8a6f6e4437de03279d0192bf149862b79c4145df5aa11b5dba6,0x7e54c6f0160a6af0e0f831d5b222c13542996f9b928c51741f322b9298b0578282299087a42b99914c84de64aa7799aa3b25eb9827c764]) (by decide+kernel)
def s15d7_1:=s15s 40 [0xf9bd8fcdfc7e1da50beb03b4bf603b4ba1db18ba8663f6571f9078fd9547eca63f3951f9480572900beb2015ca3e017c2ee015c2ee017c4c6015ec402fc68057,0x85a3f4251fb2e8fca347e8363f0bb4332f9c18fc2ec64cbe5123f2e31fa1a8fd96c7ecb23f2918be51f18be17718be3863f1c38c5f3931]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s15l7_1:s15L7 s15d7_1:=s15g7 (s15h 575 102 [0x72ecdf110d08b5eb10a642c8ac25b2b121a13546f29f0b718035f731b851fa910fac770bd73012c9e4eeaa7cdf18e5230317ff1b01c3b378affc6d76c82ca04,0xd4340dcb948803bf732a856d9b844f25323714067787a8a13789e4076ec9e6990075ec8ba171c04985679a66b7c438b880ca649e605ae003a7649244f229fc6c,0x8c964806280f5dacf324c8e2cc8990b0806dee64fc285f905bf0a131938064e09c2322fcc521664e210a4e33227e00d9dbf20acc655c3b2fc01e7b01e3b9940,0x3f09105ae7043ff7e1220322419913f2231095f9110c46203007eec0642d2a32fe1003d763700cbfce22c4b22c6328887fc06eeca1e98a03e7603df61333c8dd,0x3422821fc083ec082ec081ed6510986445fc20080ec6e21450f88c8801afb1b902cc852717e45cb94ee287c4a6895bbac5e28fdbe007fee656441ff80c516199,0x5e81ac20646806534d0b2964004377be204085ec6443112b9fc24c5b9c3110109d910cc2eacd6190ad0a03a76]) (by decide+kernel)
def s15d7_2:=s15s 6 [0xb9c7e38a3f65f1f9748fc48c7a2463f]
set_option maxHeartbeats 0 in
theorem s15l7_2:s15L7 s15d7_2:=s15g7 (s15h 81 135 [0x1f84cccef4632cbc2561df6677ae082892f5ccda442f77e5d248ae36134cbb24fc606cc6b099a62f305e84033099916cc]) (by decide+kernel)
def s15_d_7:=(s15d7_0++(s15d7_1++s15d7_2))
theorem s15_l_7:s15L7 s15_d_7:=(LA s15l7_0 (LA s15l7_1 s15l7_2))
def s15_x_7:=toC256 s15_d_7
set_option maxHeartbeats 0 in
theorem s15_n_7:86=s15_d_7.length:=by decide+kernel
def s15_d_8:=s15s 14 [0xa0fd60fca3c7e1763f1311fd81fc61f8a1f8768fc4cc7f007e187e1523f103f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s15_l_8:LevelN true s15_T 8 s15_d_8:=levelStep_fast (nl:=86) (nx:=s15_x_7) (s15h 501 69 [0xe73e48ecf349a3a5e8baa1dd4bea8fcd73a43eb2fe93e71783cbdb61819e9c278f2161abd3678bd1fb317c8e4fb4d167af383d794cbe5746db176cc9f5f61ebc,0x415302aa2ba0f2f5749d7cfa65f2ba36dae5cb2f8e1b33d21aebd810d07b33328bdf5082592fd083c2e727e920d65f27b617675d8ac767356a93fa171b40d7a3,0xaa7093f48bb99da6010be173475e17393cbf1a3315815d07d7b42ceb18885af581c807f97260894966a2b4e12a4622572f9f4171c2f4bc5c90b84beb2fe93c5f,0x4bea60fb8979fa2f2fa87caacfd2aee47618849e17194858facacf3290b9f280cc0912ff9ffceb314c652564f0bd35128673e17476629597c58ee5c9fa2f50ee,0x17ca02641636541294c47240bc02423fd6612fe93f4f074205ff5cc51749e5f58b559c5e4a6e31637eb909d22c2747c1da63109542f]) s15_cfg s15_l_7 s15_n_7 rfl (by decide+kernel)
def s15_x_8:=toC256 s15_d_8
set_option maxHeartbeats 0 in
theorem s15_n_8:14=s15_d_8.length:=rfl
def s15_d_9:=s15s 1 [31]
set_option maxHeartbeats 0 in
theorem s15_l_9:LevelN true s15_T 9 s15_d_9:=levelStep_fast (nl:=14) (nx:=s15_x_8) (s15h 25 69 [0x34d29ed17675b4bfb393f47afd]) s15_cfg s15_l_8 s15_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def s16_T:Nat:=0xeefaeefaeefaeefa
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
def s16_Z:List SliceD:=[]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=fun _ h=>by cases h
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s16_QM:List Nat:=[1,4,0x100,0x1000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 3 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0xeee2eee2eee2eee2
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s17_B s3_B s3_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s17_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 4 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0xeae8ea48eae8ea48
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s18_B s9_B s9_L (by decide+kernel)
theorem s18_s_1:SliceProp true s18_R s18_T (0xcc000000cc,3,[0,2],false):=mkSlice (w:=2) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_2:SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,4,[3,4,1,2],false):=mkSlice (w:=1) s18_B s16_B s16_L (by decide+kernel)
theorem s18_s_3:SliceProp true s18_R s18_T (0xf000f000f000f0,3,[4,1,0],false):=mkSlice (w:=4) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_4:SliceProp true s18_R s18_T (0xaa00aa00aa00aa,3,[4,1,2],false):=mkSlice (w:=1) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_5:SliceProp true s18_R s18_T (0xcc00cc00cc00cc,4,[4,0,2],false):=mkSlice (w:=2) s18_B s11_B s11_L (by decide+kernel)
theorem s18_s_6:SliceProp true s18_R s18_T (0xcccc0000cccc,4,[3,0,2],false):=mkSlice (w:=2) s18_B s11_B s11_L (by decide+kernel)
theorem s18_s_7:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false):=mkSlice (w:=4) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_8:SliceProp true s18_R s18_T (0xff000000ff,4,[1,0,2],false):=mkSlice (w:=0) s18_B s8_B s8_L (by decide+kernel)
theorem s18_s_9:SliceProp true s18_R s18_T (0xffff0000ffff,6,[3,1,0,2],false):=mkSlice (w:=0) s18_B s13_B s13_L (by decide+kernel)
theorem s18_s_10:SliceProp true s18_R s18_T (0xf0f00000f0f0,3,[3,1,0],false):=mkSlice (w:=4) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_11:SliceProp true s18_R s18_T (0xff00ff00ff00ff,6,[4,1,0,2],false):=mkSlice (w:=0) s18_B s12_B s12_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xff000000ff0000,4,[0,1,2],false),(0xcc000000cc,3,[0,2],false),(0xaaaaaaaaaaaaaaaa,4,[3,4,1,2],false),(0xf000f000f000f0,3,[4,1,0],false),(0xaa00aa00aa00aa,3,[4,1,2],false),(0xcc00cc00cc00cc,4,[4,0,2],false),(0xcccc0000cccc,4,[3,0,2],false),(0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false),(0xff000000ff,4,[1,0,2],false),(0xffff0000ffff,6,[3,1,0,2],false),(0xf0f00000f0f0,3,[3,1,0],false),(0xff00ff00ff00ff,6,[4,1,0,2],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s18_s_0
 · exact s18_s_1
 · exact s18_s_2
 · exact s18_s_3
 · exact s18_s_4
 · exact s18_s_5
 · exact s18_s_6
 · exact s18_s_7
 · exact s18_s_8
 · exact s18_s_9
 · exact s18_s_10
 · exact s18_s_11
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(9,[(3,0,2)]),(9,[(0,2,3)]),(11,[]),(11,[(0,2,3)]),(11,[(0,2,3),(3,4,1)]),(9,[(0,2,3),(3,4,1)]),(9,[(3,2,3)]),(9,[(3,2,3),(1,4,0)])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[3,6,9,11,13,14,15,19,21,22,23,25,27,29,30,31],[0,1,2,4,5,7,8,10,12,16,17,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[8,64,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s18_QM:List Nat:=[1,2,4,16,32,0x80,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 19 19 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (22,6)) else (65539,5)) else (bif bt v 4 then (13,5) else (7,5))) else (bif bt v 3 then (65544,4) else (2,4))) else (bif bt v 2 then (65542,3) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s18s:=Packed.states g_in5 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 5 [0x5da322432ef1c72197687690d9845ec9238e2f649]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 22 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
def s18_x_3:=toC256 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3:5=s18_d_3.length:=rfl
def s18_d_4:=s18s 29 [0x8e712872476658055437185238e389092c71c2a4962f630a4d17b0fb268bdc02ab318bd934e3c5ecaa71e3717b397269459cb934bbd515454c6148e3d630a4b,0x5de1f64766d1790787d938bb44e5da38e471c7191258e387692d0ee011e033591d9a46e41f00ac38f008eccf0]
set_option maxHeartbeats 0 in
theorem s18_l_4:LevelN true s18_T 4 s18_d_4:=levelStep_fast (nl:=5) (nx:=s18_x_3) (s18h 13 22 [0x481226b78fbf611]) s18_cfg s18_l_3 s18_n_3 rfl (by decide+kernel)
def s18_x_4:=toC256 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4:29=s18_d_4.length:=rfl
abbrev s18L5:=LevelN true s18_T 5
theorem s18g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s18_T 4 19 19 29 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s18_PM s18_QM s18_C16 s18_K16 s18_t.perms s18_x_4 Wp hs=true):s18L5 Wp:=levelStep_fast (nl:=29) (nx:=s18_x_4) hs s18_cfg s18_l_4 s18_n_4 rfl h
def s18d5_0:=s18s 40 [0x548c896c3b42a4b61521f64f0a980570a9397278bd8f45ec7e1522f65d28b0a92eaa18527aa1912e8a98dd9bc7e206149e1da20ba203ec9e22015c7ac7e8623f,0x6148e32300ae1db00af003ec8f010e48f00e24af0064caf00a44ae71630a4f4371bb388fc3b4484b62421f64f121805737d1f8418dc5547a2aa3f0a9185278,0x7687d93c71c5f]
set_option maxHeartbeats 0 in
theorem s18l5_0:s18L5 s18d5_0:=s18g5 (s18h 106 22 [0xc8cdda124d10b463acb0093983209d591801b81f6946fc79a125c104408191cc1d70b314751c5b1326224baca4f84065f34b19]) (by decide+kernel)
def s18d5_1:=s18s 6 [0x10ec5e5de376731f8768c293c83c7e3221f64f]
set_option maxHeartbeats 0 in
theorem s18l5_1:s18L5 s18d5_1:=s18g5 (s18h 21 49 [0xe4bbc024933544a4a0a11a390e]) (by decide+kernel)
def s18_d_5:=(s18d5_0++s18d5_1)
theorem s18_l_5:s18L5 s18_d_5:=(LA s18l5_0 s18l5_1)
def s18_x_5:=toC256 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5:46=s18_d_5.length:=by decide+kernel
def s18_d_6:=s18s 11 [0xc28bc6447e1da3f0fb17c01b9c58fc4847e007e1523f543f103f]
set_option maxHeartbeats 0 in
theorem s18_l_6:LevelN true s18_T 6 s18_d_6:=levelStep_fast (nl:=46) (nx:=s18_x_5) (s18h 180 22 [0x190a3496a8477063168924aa0fdca29673190a287a8be8b1c414c9177c28a20cc61ba6186040761a2ecf13a1aa7e886e294950f5acf9dbc4186463045d8963c8,0x10660a214cd549451433c424146aa4a1bcc198cf3c322c7c98a92dc9f3]) s18_cfg s18_l_5 s18_n_5 rfl (by decide+kernel)
def s18_x_6:=toC256 s18_d_6
set_option maxHeartbeats 0 in
theorem s18_n_6:11=s18_d_6.length:=rfl
def s18_d_7:=s18s 1 [31]
set_option maxHeartbeats 0 in
theorem s18_l_7:LevelN true s18_T 7 s18_d_7:=levelStep_fast (nl:=11) (nx:=s18_x_6) (s18h 17 22 [0xb2162c85359d766]) s18_cfg s18_l_6 s18_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T:Nat:=0xeaeee800eaeee8
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false):=mkSlice (w:=0) s19_B s10_B s10_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,1,2,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000]
def s19_QM:List Nat:=[1,2,4,16,0x100,0x1000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 1 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_7:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 4 [0]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T:Nat:=0xefefe320efefe32
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s20_B s6_B s6_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x5555555555555555,7,[1,2,3,4],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,4,5,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27],[0,2,3,6,7,8,16,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,16,32,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def s20_QM:List Nat:=[1,4,8,64,0x80,0x100,0x10000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_7:=s20s 1 [31]
set_option maxHeartbeats 0 in
theorem s20_l_7:LevelN true s20_T 7 s20_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T:Nat:=0xff3fef20ff3fef2
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s21_B s4_B s4_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x5555555555555555,7,[1,2,3,4],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,4,5,6,7,9,10,11,12,13,14,15,16,17,20,21,22,23,24,25,26,27],[0,2,3,8,18,19,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def s21_QM:List Nat:=[1,4,8,0x100,0x40000,0x80000,0x10000000,0x20000000,0x40000000,0x80000000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 0x3ff 22 10 0x400 (ofL [0x4010040100401,0x4010040100401,0x4010040100401,0x40100401]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_7:=s21s 1 [31]
set_option maxHeartbeats 0 in
theorem s21_l_7:LevelN true s21_T 7 s21_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T:Nat:=0xeaeeea00eaeeea
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
def s22_Z:List SliceD:=[]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=fun _ h=>by cases h
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,2,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000]
def s22_QM:List Nat:=[1,4,16,0x100,0x1000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 0 0 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in5 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [31]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 3 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T:Nat:=0x28a828a828a828a8
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s23_B s8_B s8_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,32,0x80,0x800,0x2000]
def s23_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 4 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T:Nat:=0xaa80aa80aa80aa8
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s24_B s8_B s8_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,32,0x80,0x200,0x800]
def s24_QM:List Nat:=[1,2,4,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 4 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T:Nat:=0xee00ee00ee00ee0
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s25_B s8_B s8_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[32,64,0x80,0x200,0x400,0x800]
def s25_QM:List Nat:=[1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T:Nat:=0xffe0ffe0ffe0ffe
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s26_B s1_B s1_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def s26_QM:List Nat:=[1,0x1000,0x2000,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T:Nat:=0x3efe3efe3efe3efe
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s27_B s1_B s1_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s27_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_4:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 4 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T:Nat:=0x8a808a808a808a8
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[8,32,0x80,0x800]
def s28_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 3 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0xefe0efe0efe0efe
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s29_B s5_B s5_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s29_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 4 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T:Nat:=0xaafcaafcaafcaafc
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s30_B s3_B s3_L (by decide+kernel)
def s30_Z:List SliceD:=[(0x3333333333333333,3,[0,2,3],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s30_QM:List Nat:=[1,2,0x100,0x400,0x1000,0x4000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in4 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [15]
set_option maxHeartbeats 0 in
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 4 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:Nat:=0x2eee2eee2eee2eee
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s31_B s5_B s5_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s31_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_3:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_3:LevelN true s31_T 3 s31_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 4 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T:Nat:=0x9898989898989898
def s32_R:List Nat:=[0,1,2]
def s32_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s32_B s0_B s0_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[8,16,0x80]
def s32_QM:List Nat:=[1,2,4,32,64]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 31 3 5 32 0x421 0x7fff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in3 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_3:=s32s 1 [7]
set_option maxHeartbeats 0 in
theorem s32_l_3:LevelN true s32_T 3 s32_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 4 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def stop_T:Nat:=0x77cc76fe72fa0000
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,16,17),(1,25,27),(2,16,20),(3,19,27),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xa0a0000000000000,3,[1,3],false):=mkSlice (w:=53) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x1100110011001100,4,[2,4,5],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xf0000000000,3,[0,1],false):=mkSlice (w:=40) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x1111111111111111,6,[3,2,4,5],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x20002000200020,3,[4,5],false):=mkSlice (w:=5) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xff0000000000,4,[2,0,1],false):=mkSlice (w:=40) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xf0f0000000000000,4,[1,3,0],false):=mkSlice (w:=52) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0x22002200220022,3,[4,5],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0x55005500550055,6,[1,2,5,4],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x11001100110011,4,[2,4,5],false):=mkSlice (w:=0) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x1111111100000000,3,[3,2,4],false):=mkSlice (w:=32) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0x1111000011110000,3,[3,2,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xff000000ff00,5,[5,2,0,1],false):=mkSlice (w:=8) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xffff00000000,5,[2,0,1,3],false):=mkSlice (w:=32) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xcccc0000,3,[2,0,3],false):=mkSlice (w:=18) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xff000000,3,[2,0,1],false):=mkSlice (w:=24) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,7,[4,5,1,3],false):=mkSlice (w:=5) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x33003300330033,5,[0,2,4,5],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xf000f000f000f00,7,[5,4,0,1],false):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0x202020202020202,4,[3,4,5],false):=mkSlice (w:=1) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x3000300030003,4,[0,4,5],false):=mkSlice (w:=0) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xf0000000f00,4,[5,0,1],false):=mkSlice (w:=8) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xf0f00000f0f0000,7,[5,0,1,3],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0x300030003000300,4,[0,4,5],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xcccccccc,4,[4,2,0,3],false):=mkSlice (w:=2) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f00000000,4,[0,1,3],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xf0f0f0f00000000,7,[4,1,3,0],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0x55000000550000,3,[1,2,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x303030303030303,6,[3,0,4,5],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf000f0000000000,4,[4,0,1],false):=mkSlice (w:=40) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xf000f000f000f,6,[1,0,5,4],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xff00ff0000000000,5,[2,4,0,1],false):=mkSlice (w:=40) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0x10001000100010,3,[4,5],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xffffffff00000000,8,[2,4,1,3,0],false):=mkSlice (w:=32) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xffff0000,4,[2,0,1,3],false):=mkSlice (w:=16) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[5,4,2,0,1],false):=mkSlice (w:=8) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[2,5,0,3],false):=mkSlice (w:=18) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[2,5,0,1,3],false):=mkSlice (w:=16) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0f00000f0f,5,[5,0,1,3],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0x5555555555555555,8,[5,2,4,1,3],false):=mkSlice (w:=0) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0x303030300000000,3,[3,0,4],false):=mkSlice (w:=32) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0x1010101010101010,4,[3,4,5],false):=mkSlice (w:=4) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xcccccccccccccccc,5,[5,4,2,0,3],false):=mkSlice (w:=2) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[5,4,0,3],false):=mkSlice (w:=2) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xc0c00000c0c0000,3,[5,0,3],false):=mkSlice (w:=18) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xa0a000000000000,3,[1,3],false):=mkSlice (w:=49) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xff00ff00,4,[4,2,0,1],false):=mkSlice (w:=8) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0x303000003030000,3,[3,0,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xff000000ff0000,4,[1,0,2,5],false):=mkSlice (w:=16) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xf0f000000000000,4,[1,3,0],false):=mkSlice (w:=48) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xf0000000f0000,3,[1,0,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,3,4],true):=mkSlice (w:=33) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xf0000000f000000,3,[5,0,1],false):=mkSlice (w:=24) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,10,[5,4,0,1,3],false):=mkSlice (w:=0) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xa000a000a000a,4,[1,4,5],false):=mkSlice (w:=1) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xff000000ff000000,4,[2,5,0,1],false):=mkSlice (w:=24) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,7,[4,5,1,3],false):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0x50005000500050,4,[1,4,5],false):=mkSlice (w:=4) stop_B s11_B s11_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xa0a0000000000000,3,[1,3],false),(0x1100110011001100,4,[2,4,5],false),(0xf0000000000,3,[0,1],false),(0x1111111111111111,6,[3,2,4,5],false),(0x20002000200020,3,[4,5],false),(0xff0000000000,4,[2,0,1],false),(0xf0f0000000000000,4,[1,3,0],false),(0x22002200220022,3,[4,5],false),(0x55005500550055,6,[1,2,5,4],false),(0x11001100110011,4,[2,4,5],false),(0x1111111100000000,3,[3,2,4],false),(0x1111000011110000,3,[3,2,5],false),(0xff000000ff00,5,[5,2,0,1],false),(0xffff00000000,5,[2,0,1,3],false),(0xcccc0000,3,[2,0,3],false),(0xff000000,3,[2,0,1],false),(0xa0a0a0a0a0a0a0a0,7,[4,5,1,3],false),(0x33003300330033,5,[0,2,4,5],false),(0xf000f000f000f00,7,[5,4,0,1],false),(0x202020202020202,4,[3,4,5],false),(0x3000300030003,4,[0,4,5],false),(0xf0000000f00,4,[5,0,1],false),(0xf0f00000f0f0000,7,[5,0,1,3],false),(0x300030003000300,4,[0,4,5],false),(0xcccccccc,4,[4,2,0,3],false),(0xf0f00000000,4,[0,1,3],false),(0xf0f0f0f00000000,7,[4,1,3,0],false),(0x55000000550000,3,[1,2,5],false),(0x303030303030303,6,[3,0,4,5],false),(0xf000f0000000000,4,[4,0,1],false),(0xf000f000f000f,6,[1,0,5,4],false),(0xff00ff0000000000,5,[2,4,0,1],false),(0x10001000100010,3,[4,5],false),(0xffffffff00000000,8,[2,4,1,3,0],false),(0xffff0000,4,[2,0,1,3],false),(0xff00ff00ff00ff00,8,[5,4,2,0,1],false),(0xcccc0000cccc0000,4,[2,5,0,3],false),(0xffff0000ffff0000,8,[2,5,0,1,3],false),(0xf0f00000f0f,5,[5,0,1,3],false),(0x5555555555555555,8,[5,2,4,1,3],false),(0x303030300000000,3,[3,0,4],false),(0x1010101010101010,4,[3,4,5],false),(0xcccccccccccccccc,5,[5,4,2,0,3],false),(0xc0c0c0c0c0c0c0c,4,[5,4,0,3],false),(0xc0c00000c0c0000,3,[5,0,3],false),(0xa0a000000000000,3,[1,3],false),(0xff00ff00,4,[4,2,0,1],false),(0x303000003030000,3,[3,0,5],false),(0xff000000ff0000,4,[1,0,2,5],false),(0xf0f000000000000,4,[1,3,0],false),(0xf0000000f0000,3,[1,0,5],false),(0xa0a0a0a00000000,4,[1,3,4],true),(0xf0000000f000000,3,[5,0,1],false),(0xf0f0f0f0f0f0f0f,10,[5,4,0,1,3],false),(0xa000a000a000a,4,[1,4,5],false),(0xff000000ff000000,4,[2,5,0,1],false),(0xa0a0a0a0a0a0a0a,7,[4,5,1,3],false),(0x50005000500050,4,[1,4,5],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
 · exact stop_s_55
 · exact stop_s_56
 · exact stop_s_57
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(16,[(2,1,2)]),(25,[]),(3,[(0,2,3)]),(8,[(3,0,2)]),(26,[]),(27,[]),(16,[(2,0,2)]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(18,[(2,0,3)]),(35,[(2,0,4)]),(36,[]),(37,[(2,1,3)]),(38,[]),(8,[(0,2,3)]),(39,[]),(40,[]),(41,[]),(26,[(3,1,3)]),(42,[]),(43,[]),(26,[(2,0,1)]),(16,[(2,0,3)]),(22,[(0,1,2)]),(22,[(0,1,3)]),(26,[(0,2,3)]),(22,[(2,0,2)]),(26,[(3,1,2)]),(16,[(2,1,3)]),(39,[(0,0,2)]),(26,[(0,1,3)]),(44,[]),(39,[(1,0,2)]),(45,[]),(46,[]),(39,[(2,0,2)]),(47,[]),(35,[(1,1,4)]),(48,[]),(39,[(3,0,2)]),(8,[(3,2,3)]),(33,[(0,2,3)]),(33,[(3,2,3)]),(37,[(0,1,3)]),(49,[]),(50,[]),(26,[(0,1,2)]),(37,[(0,3,4)]),(39,[(1,0,2),(2,5,3)]),(18,[(2,0,2)]),(22,[(2,1,2)]),(37,[(2,1,4)]),(18,[(2,2,3)]),(33,[(0,2,4)]),(3,[(0,2,3),(3,4,1)]),(39,[(2,0,3)]),(30,[(0,2,3)]),(37,[(0,1,4)]),(18,[(0,0,2)]),(37,[(3,3,4)]),(37,[(1,3,4)]),(28,[(0,2,3)]),(18,[(1,1,2)]),(22,[(0,2,3)]),(30,[(3,0,2)]),(18,[(1,1,3)]),(22,[(2,0,3)]),(18,[(3,1,2)]),(39,[(3,0,2),(1,5,3)]),(33,[(1,1,2)]),(8,[(3,2,3),(1,4,0)]),(37,[(2,3,4)]),(8,[(0,2,3),(3,4,1)]),(22,[(3,2,3)]),(26,[(0,1,3),(3,4,2)]),(51,[]),(39,[(2,2,4)]),(39,[(2,0,4)]),(39,[(0,0,2),(3,5,1)]),(52,[]),(39,[(2,0,4),(3,5,2)]),(39,[(1,0,2),(0,5,1)]),(37,[(2,2,4)]),(22,[(1,2,3)]),(39,[(2,0,3),(0,5,2)]),(39,[(2,2,4),(3,5,0)]),(53,[(0,0,1),(2,5,3)]),(37,[(0,2,4),(3,5,1)]),(33,[(3,2,4),(3,5,3)]),(22,[(0,0,3)]),(37,[(0,2,3),(3,5,1)]),(39,[(0,0,1)]),(39,[(0,1,2)]),(22,[(0,2,3),(3,4,0)]),(53,[(3,3,0),(0,4,1),(1,5,6)]),(53,[(0,0,3),(3,5,1)]),(53,[(3,3,0),(0,4,1),(2,5,6)]),(53,[(2,0,3),(3,3,4)]),(53,[(2,0,3),(0,5,1)]),(53,[(2,0,3),(3,5,1)]),(39,[(0,0,2),(1,5,1)]),(39,[(2,1,2)]),(39,[(3,0,1)]),(53,[(0,0,1),(1,5,3)]),(53,[(2,0,3),(0,5,4)]),(54,[]),(39,[(2,0,3),(2,5,2)]),(22,[(2,0,2),(3,4,1)]),(55,[]),(53,[(3,3,1),(0,5,0),(3,6,2)]),(53,[(2,0,3),(2,2,3)]),(53,[(2,0,3),(2,1,3)]),(53,[(0,4,0),(3,5,1),(1,6,3)]),(39,[(2,0,3),(2,0,2)]),(53,[(0,0,1),(3,5,2)]),(53,[(0,0,1),(3,3,4)]),(53,[(2,0,3),(3,5,4)]),(39,[(0,0,2),(2,5,4)]),(39,[(2,0,3),(0,0,2)]),(37,[(0,3,4),(1,3,4)]),(53,[(2,0,3),(3,5,2)]),(39,[(3,4,0),(3,5,2),(1,3,6)]),(53,[(0,1,4),(3,5,0)]),(53,[(0,3,4),(0,0,1)]),(53,[(0,0,4),(3,5,1)]),(53,[(0,2,4),(0,0,1)]),(53,[(0,0,1)]),(18,[(2,0,3),(2,2,3)]),(53,[(3,3,1),(3,5,0),(3,3,0)]),(53,[]),(53,[(0,0,1),(2,2,3)]),(53,[(0,2,3),(0,0,1)]),(56,[(2,1,2)]),(53,[(0,0,3),(3,3,4)]),(53,[(0,1,4),(2,0,3)]),(53,[(2,1,3)]),(53,[(0,0,4)]),(53,[(0,1,4)]),(53,[(2,0,3)]),(53,[(0,3,4),(2,0,3)]),(53,[(2,1,3),(2,2,3)]),(26,[(2,0,1),(3,1,3)]),(53,[(0,3,4),(3,5,1)]),(53,[(0,1,3),(3,5,0)]),(53,[(3,3,4)]),(57,[]),(53,[(0,1,4),(1,5,3)]),(53,[(0,0,4),(1,5,3)]),(53,[(2,1,3),(3,5,0)]),(53,[(2,0,3),(0,2,4)]),(53,[(0,3,4),(3,5,0)]),(22,[(2,0,2),(0,2,3)]),(39,[(3,0,2),(2,2,4)]),(53,[(0,2,4)]),(39,[(2,2,4),(2,0,3)]),(53,[(2,1,3),(3,5,2)]),(53,[(3,3,0),(0,5,1),(3,6,2)]),(53,[(2,0,3),(0,2,3)]),(53,[(3,3,4),(3,5,0)]),(53,[(2,0,3),(0,5,2)]),(53,[(0,0,1),(0,5,2)]),(22,[(3,2,3),(3,4,1)]),(53,[(0,2,3)]),(39,[(2,0,2),(2,0,4)]),(53,[(0,3,4)]),(53,[(0,0,3)]),(53,[(0,1,3)]),(39,[(2,1,2),(1,5,3)]),(39,[(3,0,1),(1,5,3)]),(56,[]),(18,[(2,0,3),(1,4,2)]),(53,[(2,1,3),(3,3,4)]),(53,[(2,2,3)]),(39,[(2,2,4),(0,0,2)]),(53,[(0,0,3),(2,1,3)]),(53,[(0,2,4),(3,3,0),(1,6,5)]),(39,[(2,0,3),(2,5,4)]),(39,[(2,0,4),(0,0,2)]),(39,[(3,0,2),(3,5,1)]),(39,[(0,0,1),(0,1,2)]),(39,[(3,4,0),(3,5,2),(3,2,0)]),(53,[(3,3,4),(3,5,1)]),(53,[(0,1,3),(2,0,3)]),(39,[(2,0,2),(3,5,1)]),(39,[(3,3,0),(0,5,2),(3,6,1)]),(39,[(0,1,2),(3,5,0)]),(39,[(3,3,0),(3,4,2),(3,6,5)]),(39,[(2,1,2),(3,0,1)]),(39,[(2,1,2),(3,5,0)]),(53,[(2,1,3),(0,2,4)]),(39,[(0,0,1),(3,5,2)]),(39,[(3,4,0),(3,5,2),(0,2,0)]),(39,[(2,0,4),(2,0,3)]),(39,[(0,0,1),(0,5,2)]),(53,[(0,0,3),(2,2,3)]),(53,[(3,3,0),(3,5,2),(0,5,1)]),(39,[(3,0,1),(3,5,2)]),(39,[(0,2,0),(2,1,5),(1,6,3)]),(39,[(0,1,2),(2,0,2)]),(26,[(3,1,2),(0,2,3)]),(26,[(3,1,2),(3,4,3)]),(39,[(0,2,0),(1,1,5),(3,4,5)]),(39,[(3,4,2),(2,2,0),(1,6,3)]),(39,[(2,0,3),(0,1,2)]),(39,[(2,0,3),(2,1,2)]),(39,[(2,0,3),(0,0,1)]),(39,[(2,1,2),(0,0,2)]),(53,[(0,2,4),(3,3,1),(1,6,5)]),(53,[(3,3,1),(3,3,0),(3,6,2)]),(39,[(2,2,4),(0,0,1)]),(39,[(3,3,0),(2,5,4),(2,5,2)]),(39,[(2,0,3),(0,5,1)]),(53,[(0,2,3),(3,3,0),(0,6,1)]),(39,[(2,0,4),(0,1,2)]),(39,[(3,3,0),(2,5,4),(3,6,2)]),(39,[(2,1,2),(1,5,3),(2,1,0)]),(39,[(2,2,4),(0,1,2)]),(39,[(2,0,4),(0,0,1)]),(39,[(3,3,0),(3,4,2),(3,6,0)]),(39,[(3,3,0),(3,4,0),(3,6,2)]),(39,[(0,1,2),(0,0,2)]),(39,[(3,3,0),(0,2,0),(2,1,6)]),(53,[(3,3,1),(3,5,2),(3,3,0)]),(39,[(0,1,2),(3,4,0),(3,6,2)]),(39,[(2,1,0),(1,5,3),(3,4,2)]),(39,[(2,1,2),(3,4,0),(1,5,6)]),(39,[(3,3,0),(0,1,2),(3,6,0)]),(39,[(3,4,0),(3,5,2),(0,2,0),(2,1,7)]),(39,[(0,2,0),(2,1,5),(1,6,4),(0,7,2)]),(39,[(2,1,2),(2,0,4)]),(18,[(1,1,3),(2,4,2)]),(39,[(2,1,2),(1,5,3),(3,4,0)]),(39,[(3,3,0),(2,1,2),(3,6,5)]),(39,[(3,0,1),(2,2,4)]),(37,[(2,1,4),(3,5,2)]),(53,[(0,1,0),(2,2,5),(1,6,3)]),(39,[(3,4,2),(0,2,0),(2,1,6)]),(39,[(0,2,0),(2,1,5),(1,6,4)]),(39,[(0,1,2),(3,5,0),(3,4,0)]),(39,[(2,1,2),(1,5,3),(3,4,0),(3,7,2)]),(53,[(3,3,1),(3,5,2),(3,6,0)]),(39,[(3,4,0),(0,2,0),(2,1,6)]),(39,[(0,1,0),(3,5,2),(3,4,2)]),(39,[(2,1,2),(3,4,0),(3,6,2),(1,3,7)]),(53,[(3,3,0),(3,5,2),(3,6,1)]),(39,[(2,1,2),(3,4,0),(3,6,2)]),(39,[(0,2,0),(2,1,5),(3,4,5)]),(39,[(0,1,2),(3,4,0),(3,6,2),(1,3,7)]),(53,[(3,3,4),(3,5,2)]),(18,[(1,2,3),(2,2,3)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[17,19,20,21,22,23,25,28,29,30,33,34,35,36,37,38,39,41,42,44,45,46,50,51,54,55,56,57,58,60,61,62],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,24,26,27,31,32,40,43,47,48,49,52,53,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x10000000,0x20000000,0x40000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x1000000,0x4000000,0x8000000,0x80000000,0x100000000,0x10000000000,0x80000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x800000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 280 280 0xffffffff 32 32 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (80,11) else (77,11)) else (103,10)) else (bif bt v 9 then (76,10) else (75,10))) else (bif bt v 8 then (bif bt v 9 then (74,10) else (73,10)) else (bif bt v 9 then (70,10) else (67,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (63,10) else (62,10)) else (bif bt v 9 then (60,10) else (59,10))) else (bif bt v 8 then (bif bt v 9 then (58,10) else (57,10)) else (bif bt v 9 then (56,10) else (51,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (49,10) else (42,10)) else (bif bt v 9 then (41,10) else (37,10))) else (bif bt v 8 then (bif bt v 9 then (26,10) else (24,10)) else (87,9))) else (bif bt v 7 then (bif bt v 8 then (71,9) else (54,9)) else (bif bt v 8 then (53,9) else (48,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (47,9) else (45,9)) else (bif bt v 8 then (44,9) else (43,9))) else (bif bt v 7 then (bif bt v 8 then (35,9) else (34,9)) else (bif bt v 8 then (32,9) else (23,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (16,9) else (5,9)) else (52,8)) else (bif bt v 7 then (50,8) else (40,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (33,8) else (31,8)) else (bif bt v 7 then (30,8) else (28,8))) else (bif bt v 6 then (bif bt v 7 then (27,8) else (25,8)) else (bif bt v 7 then (18,8) else (17,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (15,8) else (9,8)) else (bif bt v 7 then (8,8) else (3,8))) else (bif bt v 6 then (65540,7) else (22,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (21,7) else (20,7)) else (bif bt v 6 then (19,7) else (12,7))) else (bif bt v 5 then (bif bt v 6 then (10,7) else (7,7)) else (bif bt v 6 then (6,7) else (4,7)))) else (bif bt v 4 then (bif bt v 5 then (65544,6) else (65541,6)) else (bif bt v 5 then (65538,6) else (14,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (13,6) else (11,6)) else (65542,5)) else (bif bt v 4 then (65539,5) else (65537,5))) else (bif bt v 3 then (65543,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 18 [0x49e01be007b4e2a8882590023d987821f8e4c780479e0c81202936498e26473698f00fd6498f0399645907f87eb23c1d324c713a3cc90240010f781e05e2d0b8,0x5cfaa1a40058465410450023cf0619c202d0e]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=0) (nx:=[]) (stoph 1 283 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:18=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 280 280 18 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=18) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x698340498f800d0404f800d0bd4f800d01065a303ded011f0f9a023e00179b404980558069c13044d131f111a043a802e6809187cd0ba6847e5d04080680918,0x441072e80083923e041d31740072c4024610f7816b11a17d9e45f2d131f01ded131f0003bda1f073a98baf4d301f000bdda1f0014340834c22340833c8034241,0x7c20404f85cf840246055d708048c048881013e3d048883e0bc4417000f2e1009487c2011f01def841f0cea2125d005020e7c]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 4 283 [0xa65f04f3]) (by decide+kernel)
def stopd5_1:=stops 40 [0x83e00066b3c9f0004d442cea08f0021b250e807a109406cfa107c00f42b27c7a7c20f801e99dcf808f0078425088e0041f00056432cda0021114f80088608f8,0x8ea6814c5d120a62e83fc904ba742131d411e0112cf821300cfe7c0aca62e8033e9748920041f0422019ecf800a04d4f81354c5d10888c07c000cd1353e0335f,0x3e7040f27ce021e401c120d14c223808753e705d1688e0f22c01c124c0b384c79287c20f800a113cf80089a48f8293109]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 8 283 [0xab4b35ffd7ad93a4c93]) (by decide+kernel)
def stopd5_2:=stops 40 [0xe1d00648130c4019204c0f3240692818799204a0f324071303cc90144c00228923e1f0b1974f8734ba7c2125d4454107250f950e3e1f380479447010e27ce0b2,0x19880324496324c79006590c22430032c8890064742790064216512274019364880322153c9d003cc92200c832ce2242cac901f1119203e001cfa03e003210d3,0x6415a98f21376498f20ff6415a79323898f2740191a48863a00c92278c931e40195c34910c00cae244c8a263cb100646112]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 17 285 [0xd329ac13cc132ebd609a04f5eb2eb]) (by decide+kernel)
def stopd5_3:=stops 40 [0xb3012608a61931e40072501f00090d01f011e003204c1d1e0c8122013101c4c004c4051303d3101f002620e898446421a7c0c001fac9302fd6498f22956498f2,0xc2023930001810e0cb54000f6821c983e0c0872600056c10e4c004c1dc130013076e4c022c3263c8022a863c80045fa0c980008b0c19689000c32ed922001a,0x9b4593c8004ddc388004d9c6c910009b0953091002970953c8004d9229e4e800a39c40051ee1c41de187264c0322ba63c80077861c987a0c3b02601810e4c980,0x8813675000]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 20 290 [0x1156bf65a31688130ac9ad7ac9344f3]) (by decide+kernel)
def stopd5_4:=stops 40 [0x1303c4f201302dcf27d30ba0df0130f20033330f2001873db24400304215489f0645d3c800adb63a800ad8889e4e8005786488022d863c8008784d9d51026caa,0x90015b0933cbd048863e26262e9d009879009970f2c40261e402d4c3c004c4613c804cc87900988be7900981966d4c4412e8017fd43c804c1953c805a9809300,0x8f0019b2440032329e4e807a0c91004630c7900fde8326011e00f0648807e0c19689003010b73c800f6f43c837c006e0913e0c1267]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 23 294 [0xa34c375f44c834d82654131a4c69b04f3036843]) (by decide+kernel)
def stopd5_5:=stops 40 [0x23990c5907f87e863c9d064c71047803033c9d003033cbf064c79001c9287900b4a03261683263c96001c93c80180e43c825c3263c805a0cd0c9800b41842d22,0xb0f23052172e823c00619e2e8f0619c611e7901d2797024084be1d32e9f071823e001218869f08ce1931e45261931c418e6d31e487e98ba0fd0c98f21d10c98f,0x221869365262931c6e852638c23c00a30b4c023c00a6c90ba01e8524211e00f0a48400a30904980a7d48f80df002a9261e8c1cb9008d3]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 33 297 [0x12b53342cd34d04c934c1904c2aa6c9a46a74d1384cc090494cc09a4ed34ad402652fe75f]) (by decide+kernel)
def stopd5_6:=stops 40 [0x25422451025421c400c4421c400254c44224400254914104540023884a9e4f8254b200a11bcf8008da48f87d4871f05e238b9f461e5c8046b247c16002724930,0x174faa103c973ea46d3ea808f20df0150f201faa024c066c0543ca20411332c054161041150015065410458002ea8091200baa0208a83e3a32adf088964011cc,0x5f5f15601708882449f088823cbd0488539f0f8754ba002c232a09120047b50126002d54049823b80a87900475a879005d508224faa164faa]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 22 299 [0x4299b64ca94133653628e08626c45f]) (by decide+kernel)
def stopd5_7:=stops 19 [0xf591e21e61fac8f419d0048e7900139241a2980047f247c23e801392498001390d13c823c023d9e400a649041a611044cc4ccb00d06226658bea3c9568f240ab,0xabae11104890b08ca8208828ab8ad8889e568724b50df1ed29c8f6616b983]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 9 287 [0x12bc204a702518126c0994]) (by decide+kernel)
def stop_d_5:=(((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))++((stopd5_4++stopd5_5)++(stopd5_6++stopd5_7)))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3)) (LA (LA stopl5_4 stopl5_5) (LA stopl5_6 stopl5_7)))
def stop_x_5:=toC256 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:299=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 280 280 299 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=299) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x80109a1f427601a1f401134349c0c0089a27001a0430953000d0225401a02089c005cd0fa00d081f410201a1f49003430952400d0127014648344f92c14648f9,0xe004a68093800d01364e001e68093800d01041a6000e7411f002134049c00680b827011201a024e00340441380ab00d0126000245a024e003405b9380090208f,0x18700d0fa01e9a1f000f3434950c0079a25528f343e80340cb3e800f8b43e80340833499006810661326001a041a64300340834c80340469381801a024]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 87 283 [0x3125930a7b8a9943d6604fbb2661485333585d65ccb99d6bd361a6a530366b2faa988bac2d06a2fbeeb18c7fcb592870a0266cf728ea287f728704ea1411b7fc]) (by decide+kernel)
def stopd6_1:=stops 40 [0x28687d44685d0088d0fa00d091f001a123e9a262e86344c7d006898fa0ff18d0fabc01a1f43001ce9f42fe01a1f400335a1f001a0859f4300346c95346d80fa,0xe0f08dc7d0019f107d0010083d5380039620fa00207ccfa249245e34386291ed0a37855b4e07aae6808dd0816808dd002cad0fa01d9a1f40043da1f4014343e0,0x882101f400412409c001a1407d001021a7d084098fa17f1080fa3c2101a4a861e10812a3c201204]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 75 301 [0xe0994bfedbe5be49a528d2ed0dd37fe5fb25b1ff428634926819bdbeee988dedf74ec27ee3bdb1f41864a645a5fcc398d2298531652b74e94398927bac394c39,0xf7d0]) (by decide+kernel)
def stopd6_2:=stops 40 [0x4c7d5e2c0042705800d1824e0204b00109c242c004185a000839a3e80083983e98001073e86001073e80083823e05944203e80083a53e80281081380020864fa,0x8049c00103ae7d05798a9740120c21e4208fcba08100201230004020b14c00084983a80084823e000849d39f458028109c168820fa2c004124e0b001a13e8b08,0x5c20127001718a9f401408089c00485087d001041b25400f0820953e105d007c20fa7c2081f42ae2081f4f84043e82bc4603e800578]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 73 309 [0xf451f0c3f7338d2f91f2f85f8f97e3e1d5e9186c3ad02f89e6dbc7fd28c3697a1fa504fdf714c324c3366997ddb737efaedfd3614d79a3650facf4]) (by decide+kernel)
def stopd6_3:=stops 40 [0x12a882021d4022080895080898fa0019a20227000414d9f40040410b4a84046d812a94784044a80080411b2d000f0804116800797084a80083173e802e100918,0x2700040809f4004020cb4680081a53e80761009380063608fa7c2011f412221b1f40040ec9f412262a5d003190479001634893e91084c7c00487107c0010f101,0x36004024e0017988049c0558011c1380911009b2700040ec824e0244c5411f078402dc9c0019f100938002010f9a7000c6411e00068c1744e04024c7d00f4201,3]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 74 286 [0x3650d853609de04ff027783fa1c134c09de11ac7777365f0c13ec5f00c3f4be09f62f97fd3728c361413dc05f120f588a1973e865c97c030fdf6a09e62871ff4]) (by decide+kernel)
def stopd6_4:=stops 40 [0x1008f800201106cb4003c201105a002e100882b0f84023e003e1009387c201104e055c402209c0011d38270112004744e037c008049c0031d1009380091608f8,0x12700059c4024e0009a823e0008041e29c0031f047c0010087d5380020404f800201080a7000417a9f0004020cb4600080434a9c14e801009300063608f81ef,0xf09a9f40040659c4680246883e801e6893e8028101069c44101067d00104820d38003421067d080834c7d080498f874004024e0006c88049c00159047c62002,0xf0ac9f40]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 111 315 [0xcc2d0143c118255acdb1f0c142c09fe41e3696687a5da0e5a3186d07e861be867be97d050702818c371342f8285a3e0a0e0503163b4debf61b4dc7cd8ee47cf4,0x145c68ceb5ad05173a45bed3692687e9a4da1fa6eb2ff26e946a2f8f9b01a6c3272758ee47cf482d8f8289bd111f1d]) (by decide+kernel)
def stopd6_5:=stops 40 [0x129a2cfa74004364a83644363e800acb63e80082153e807a107138f42301f003d081014e0017b883e123c07a109c7a1180fa007bb084a9d003c212a0064220fa,0x88440083e0009a983e86001353e859c4603e8009ae03e8006688289c000cd105369c248800cd109c00942b27d009426a7d0010216512a0064620fa941b220fa0,0x18e80084a80082a13e823c0083e023dd00109c001053e7d10980107c109800d9109c00159347d0c002b27d005020a27020a263e80083a93e80083253e]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 95 326 [0xe523325d60f9a175ec69a729a899368524d29a67b975867aca009d06e7acbe827eeeda574ad9a09eb05309394d88d2850e50e3428b432871a01eb28616334d85,0x17d34d86a64da3fe50bf923e22f]) (by decide+kernel)
def stopd6_6:=stops 40 [0x1209f452a2131f45f22131f01de2131f01de2131f4202b531f4003bc41f0003bc41f41fe202b4fa104131f41fe2081f431f083e800e697420e263e9d0010692a,0xcae0b910091c5020e5e883922f402810413819d00a04270014082194e22082fb3ea20810d3e8008241a29c001048435381a14952e800d0a4a9f43124c41f4300,0x21570237420421411bad1e48bc5089e5ea26922f5a34917998904bb0f32412f823d12cbd5026a5ea21822f4455708048]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 70 344 [0x58161dea66864b4860b06f43057702b98057f02bda5344ed02f8a1a82f9c9a17e0b415bc5f05776b479aa5bc9b1f2fee69df21c15cc072f8ec6682b782f94829,0xb0e058302b9902b9815acffa2655a61a61a81a89a182c]) (by decide+kernel)
def stopd6_7:=stops 40 [0xe3c1e1880383c8042707d007010c254c003808950070082270017383e8038207d1600e0d264580383099302c01c26430b007099282a32f423c214b50855050f5,0x1c020898005ce0f200e081e401c0420990049b2c80384993c8024bb83c9c120d13d4b38247a80ece0fa00a1c1f511c17401c123e0038247d384c5d3a00e0f200,0x382478007048f20093e59384c590084e0f200e01104c8024e96401c0430913000e022440]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 151 355 [0xa88305a5e81d4368401a04ea0fdcd09d0cf4b71809a26ea0c17ffd429fb9a601a0a7b87ee698874311fd28997ea313a143609d02eb0d86e39af34e8a3650fae8,0x12a61fba3de530d09d040824d265f0f50277d032d40c630a842]) (by decide+kernel)
def stopd6_8:=stops 40 [0x8fa543931f40212a1c9c0016304393800a820e30b43000a820e5a002e54393800a880e4e0b44547d1600a8927058010d9f4595263e807670790050e0f288e0b2,0x410ea002c6082270f95174f95103e800e6903e9f2a087d001cd087d0010908612a002120822700042481f403b2a1c9c0050a872711150e3e802a243938004363,0x6480a260799203e1144917a01284b200a89068a70015121174e1e003293c96003273c9f2a047d001cd047d00163207d445]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 105 357 [0x5af14be205ab02e383f4171c0b4e05c3061807e82e19ff5ad05bf7bae6fbaf6ba1f92c1be80b7ea80b760fdc13f714dd0dd2f9f9249a04ea04ff82d9907b943,0x174dac178c1b0177c0bb605d702e9b582e780a1fbfb82e79a3016dc47482e5bd0c172c02df805b314111f860b760]) (by decide+kernel)
def stopd6_9:=stops 40 [0x64db01f430e0191f400f3234950c0079925400f323899003cc8a26528f323e80320cb3e800f8b23e803240693800c90184e180064813818019204e0032407130,0x9006570f200c8a184c8600645132c40191e4b003230990c58019264019643c803229813217f00c8fa012991c4c804a64513200c842cfa18019364a803238d932,0x39f2e86006415a990c13700c9326498ba18c931f4019263e83fc6323e8032386932180191c4c9d0064793c00c8d26431e00649]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 165 377 [0x4e9758a6e998ef2620537424d175e7ac111b40516e97c409865d6502eb0be2e97e1343af5fb298853f693452931d7ac3297d93368a1cd83af30e546cd344f594,0x3d3dcd34408669aa7c9c26e9483693469eb54e13b4f934ae40bf9e6072f88ba17cbac5349d2eb14dd3376d3d4c9b440a6e849a2ebcf58223629a]) (by decide+kernel)
def stopd6_10:=stops 40 [0xc5c00060480a2e078302409c000c090745c004c407c00980902700036e3899000db8a2647836e3e80251ee3e800b2b23e80087b23ea2322e8044647d006448f8,0xf5103203e80062481380034e80fa0018434fa0c8131f4e80064099620019026419014c0990bf86407d1e0c80d25430f0640951e0c80e264783202899000c0901,0x2c022064c8b000c49302c0069cf22c1931e4580064c99000c43a79000c54a790c2c0033658861cb000c990b286407d005019027000310c9]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 135 378 [0xebd7ea26bd54c40cde64c1d60cd60199c6bf4198c0cbe5ac19ac0cce0663032fb590d20cbed7ec78c6b58bd017dc2f4f7065b0810c17cc1827547a08ab48e943,0x10460861181a8e17c19fc8d8b5822366b08c36b586d02fb840cf6f5205f306819dc1a0e09a45f40337819cc29a1224ea84698]) (by decide+kernel)
def stopd6_11:=stops 40 [0x43b72e0026021c980008b0c6932180022c3264025045864c80045866c99003c1161932001865cf2012835432640031259e4003543024c0b0010f0c99168818f2,0x5886003c1872c528f061c99000c3832d32003e2187264003021c697018003021cb800941810e5c00060439b2e000f06043970001810ee0b8000c0880e5c00060,0xd38e3c830e4c790c0c3932640030e4c9907f8c0c393217f001872640033430e4c00061c216990c001873658830e6d81321870018726403d061c98003c1871a,0x11030e3c80440c3932001890e4c0]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 152 416 [0x880997cbe49a74a0a601d27ac5eeb41a24ed32fa0b1facbe9b0bea34edc2a032c78514e3d3be3be5f4aa986a4bb8bd2eb46b34ca67ea2c71021c715441463043,0xbd043dd00fa207dc3d4089ac4c57c420be551e4a207415d0be8be8f41d6b5]) (by decide+kernel)
def stopd6_12:=stops 40 [0xb13d3c8311f97449a0031e491d000c91000c54e7924001ae2440051cc1d40051ce1e4f000a39e400f0a39d40051ceacfa002ca1872640043c30e4c80280c3930,0x7d0009b30753000136750009b38793c00136790009b28792c001367900941367d0009b6c75003c136750009b2973e8004d84a9e40026da44fa0013627e790009,0x60871b2c40030208d96800181040935c004c04113800188364a9f062e803e0c7d0015b2e805a0c113009700182260002bc31c4c8005786049c000c3ae]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 175 434 [0x142d4d680301a86ea20c40865d68401a08cd6853a86d14413a2eb29b0c35a0301a86cd750da8e17c4718099c61b014cd7ec70b1c29aea478187e85548bd05ff,0x189e7afd4085dd369f758a6050be9d414b711500611955ac42285360eaf5932a1cc324c1]) (by decide+kernel)
def stopd6_13:=stops 40 [0x90098126790099b8fa2530018f20018944f20049e50f2580093cf20021e182255103043a80440c112a0034e10ea74003044880061cf3c80060971220018aa4f2,0x30e1e4f004c3c804c28792c0130f2012a61f4026363e801e987d009894a7d00985fe7d009950f2013128cfa01301144c9600980932013381f4026103e804ce87,0x1be003024c807e0c093000188049a64006643024c839c0060498000910c51320910cd8fa001b7744c804c347d0c0130fa01]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 215 440 [0xc6c22d136adc9c459b071b478685a7bf401c5c1b35fa00e2636126eb8e208c3682335803798a301bbc1a40dd6f442051c06fb54481c3c11881154053608a30da,0xd803a7b583e9f6af67ec83a58360e8e0074300e7e05eb073b02efacd60e6ef503448d80e5e0c4d8399a3d08072f6b07d0072b1b3debf4c490072700e461dc1c7,0x30641d9c1b4038baa0af41d8dad03af81277f714e8389a383e8af7d60eb640eb46c1360eae8f3cd3dfa00ea60]) (by decide+kernel)
def stopd6_14:=stops 40 [0x3024c00060f13c8006041e299000c0b226400305b9e4003020b74c807a0c09380018404fa00181065a340030d29f4007b411f4f83023e800ad823e8006e9c132,0x244b0336c09100f418e265e83603e9d003c1922007bf064c801eb41932007836448964a3c1922001832ce224181263e9d000c0932001815c4cb1000c09320168,0xb41b02640031d09e49520031e4003343144c804afc1932012ad064c800610b2891003230c7d3a0019b24403f066c99000c42a79253800c79000d91b]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 200 474 [0x94c23152612680820f740249b520773131362d621dc13657726d36b5a261ae69a323a290f95ed35e56a6306fa09fb8c5a80c89265f28d64d1f51a61cf229951b,0x1261a67db530b4df928a66ba83aca335ebe6c494cd7b4e59a8582d04bad372413f56b4319ad54d65e699b2144b9a6ec8ae52c9a37e4436874d3b88ec26813824,0x47b809861683ee6bd7ce395ee504c330b4d090a236e419e7da53034cb91829053f679a]) (by decide+kernel)
def stopd6_15:=stops 40 [0x890cc40032244ae0031e402d0630990c01683264b00280c992c0c98f2001b2184486000d9112001b21d6a64003640b74c8012a863c825c00630990c097001932,0xa0018d24431d000c913a0018a853208f0018f208f7400326403f0634990c01f83264f03263c8006b86922180035c48800b4863c80280c51320c5131e58800630,0x243247c002432e86000fd0c990c1d10019322fd0c98f22950c98f20ef0c98fa0c15a98f21370c98f2001de18fa0ff0c15a79004ab2e831c4c793]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 239 485 [0x181bef42cd62f73653fa51b04f034dc905310616c73dc233137de388141b33d68115ff053c0d5f644616897f46b4189bef43addc4d97588426d5f5fcd825d7ef,0xb587901304eabf05bafa1528c0d41a4288a5b85f69b92098698830351998e20a0d4c0d436501bb4c834a2d2822a52028aa8c88bad54579ac0c88bedf7a88d624,0x3d42874e4f7287e9ef65a204344dd346168a9eb1f785c2d0632733034e5904c548c26950c9c0d36e5130a8d6aa16f]) (by decide+kernel)
def stopd6_16:=stops 40 [0xd581234fab1740096411f00140719f11038cba001c648f80095e5d071a62e8007182209c004ad2e800e49751030869f4003120d14c00062422e98000c4843538,0x80db4062e5d801cb04811900397b8db7c80bb0af0480f97c2aa08f9884b64dbe25b2ee2155956f87b0096248f87d5811f40074c81f512b043a800e982089c005,0x967b8f91d9dc5d9ed1b8fa0033fa0fa01a07ccfa3c33e80eb1d9405d80d0083d5380039608db1cb41]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 96 503 [0x16d93164c590be904c73d2fd4f44b5ca0f714c13288f7c4197c4318ff8210067b87b9ee3a31f2196a2040d06a641affd96820fa61686a3819ee81f45ee8a1a]) (by decide+kernel)
def stopd6_17:=stops 40 [0x4094be0480f931d0480f90008cacf91d90480f93da01204e220440759e04110252797203ac02e0481193c4101d61b3b8bb3c1371d67867f71d6fb717663bb8bb,0x8221a7d04780407c806952ed014f9764261b280f9213006567ca03a92ec034997675f80bb3dd901d6e8f203acc850176792d501f21b20901f20011d79f278110,0x10619c4c40020c328989e041867c8004187d1310055a50f33c55a5d80503ee8138003ee4327d00141248138002]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 42 506 [0x35fa2d66b04efb53ff51d4918c2df6870f4131219d67a47fe8261c13287e8b6ca]) (by decide+kernel)
def stopd6_18:=stops 40 [0xb1650c32ec0280c33e4034b9771030cbb004830cf90096e5d861a62edd000c33cf1000c33cc30ca603cc5fc30cbb3c18668eb187830ceb3c18670f33c18650f3,0x5d80217d851320042e3527d0010f0993ae204c95602204c9d600264e3648c004c826c9480a4132093800352d8eb3051ec018297600ec4e1e600ec411f201a64b,0x15481145c000aa44138002a9744c36262ec07ad87c8069d2ec06c0cb36c034d97660bb0bb0060e50f33076c]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 63 508 [0x281758143617c138f405f24cd65417de5033d049dd7290be94711e818617c0532c735ebf7d2eb]) (by decide+kernel)
def stopd6_19:=stops 40 [0x1263e5d00140931c4005024c400a041e2988032d047c80142027c80140832d1914f811f23f20011f200574e09886f80140931004ba08f16a10008f900d3e08f9,0x43e50f3145131e6003345144c4025c943cc00a10b2891806a32edd0014d9230028854f301e851c4c7d0ac07c8032d3879996e02edd003c2923002832ce22628,0x778a4c7ca5da62ec5056a63cc00778a3e4025d9761fe282b4f3147131e6e800a34918c7400524611e0051e211ee800a4c40281451310]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 72 513 [0x840d8204c2a6103e045a245a251790f5940643be40206c764840b90093ea4205c8548102664d0293ce504941a4da0f293c81f327fca5325043a75a1526ca2bd0,0x4724475c8411b5a392811896664f09082325b2104648a4d]) (by decide+kernel)
def stopd6_20:=stops 40 [0x24e114d317601a9cbb883f65d806a52ec00fd923e47ed317600c34d1b6c001869b65a20439e658025e9e6580043924c4b043a63ccb11f977112dcbb2951498f3,0x8938010f3ac49e215624e0221d69823d804c12eced40363adab4017601aacbb883565d804bf2ec00d5923e46ad317711aa4bb2d10eccf32c0050492705800929,0x220d6976006b491f235a98bb8897e5d97ec64c79a61a62ec026197601ac4bb6af005d]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 60 521 [0xa54a952d1ca4d1ca4021a12fa4090498211435ee5d7ada0098204845154420be194fa9]) (by decide+kernel)
def stopd6_21:=stops 40 [0xe465f0e2ec711f9761020010e46422d317601154bb00117e8f9001161966d801976c75806b52ee518797661ed8bb00d665d800498a7c800d5a4093800a06b4f9,0x834c47041a63cc10e4c7c801011c7c802f51c7c80043832d191ef0438f97c0871f200bcc10e4c4042a43938014880e4e00263823e110e4c7cc40838eb00b810,0x88d6e5d801252439382f91c98f90ef1c98f94574c5d800ef1c7cfa1d80f9005ee38f900a07041a631070419e60090e]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 63 525 [0xa74fb94bf79a25337da2c0d1299c2d45e43f40c0c2fe26a2338da834fb91a864fb99a09a6d205d67a17ca4f486193f25f2fdbad0dd2d04f5375b56c6941dfd]) (by decide+kernel)
def stopd6_22:=stops 40 [0x88254226000254914226400254abc224499600254224401704a9e40025481e4f836cba009925d0009513f3c876c004a9e402c54049800503fa39388838becf3,0xe112a0014e082365a002e0a7048c000a720d92a7c14e5d007c14e7d440db08750032f0411380065e10fa0012a10c244c0004a84488004a820898000950411320,0xd2cdd000af3ac3642bcbb008b65d86685797615e12208f90015fa0127015e1225dbe1d72ec005e8eb9f415e3af80db7c15e5d8010f0a70895440a70875008814,76]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 143 529 [0x3a81820ea626a0286d14436671c10c04eaaa20da043a86e38848a876fb410ce3358461b5511ee20dd40d5414c10e950548be902267a5ad018cfd68dad63fe503,0x22d34b6d0aa0f520c100c4be85]) (by decide+kernel)
def stopd6_23:=stops 40 [0xd6d7600bb0040694eb7c08bb7c9a25dbe45d2edf35c9761def8bb0877c5dbe20d8eb0017a41b2540044481e4f82e4ba0074610eb0099e4d800834a75be08d8eb,0x89800a80822700097c11f00097c1044e02442363ac054041132004be08fa00b844cdb007970242c02ea4091a00ba90208ac00503ee1138009a608223200e8c81,0xedc01c3cdaf40176001041a54a47bc1043a4026a8208948488208d9293c0826e4a40680411b2d000f68041168003aa08227002a020]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 72 537 [0x80fdf43fbe9b3df34bd14ea1b361b41fd0cdfa0987f52269c1250ca18260aecab2d48470482280260876d350548be85d39]) (by decide+kernel)
def stopd6_24:=stops 40 [0x42325cc43b30875c40821a75800854275806bf2ec0066e8089c06c846c75801cf6c75800842a75c40870875ba0010e11230010e39e79b0001044d0b3b70060eb,0x93819b0148fa0ab0150f22f11edf482ac03e9075801d79075803b92075c84c5588c98b97633e2325d88c9309a3ac608c9309d7b8984bb1cb1192ec4647ccbbf,0x7d48ba7d4881f40098cba004c640fa01501104c9f52047d00263047d00a9d0f20df0148fa01501744c807ea4]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 82 543 [0x30d4adcc5324598cbc8efacbcfae982655267d402696b47a216944d826e9404d20bad23645b1c38a4be17d20405fa8182684323f0b8dbad04d08605]) (by decide+kernel)
def stopd6_25:=stops 40 [0x6a9024e00184823e80520f13e8054161048900a82c209324d70150122402a0ca824c805404713201501144c8042a879008550fa015081e402a103e802ea4411a,0x8049c00d02027d00d00832d1a01a0694fa0108754fa01db4024e07bf4174034106c95003da082540075481f4fb417401f683e9f68207d0abe8207d3ed008fa01,0x562598b3848977e8244b9f41225d8488ecb63afd048823e4244404bb09120d8eb7c1225d9e21b8ebd00931f403d6]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 109 548 [0x5f532422bc226eb3dc74c22dc20d691b408986ea20368761308b73b811662db7df7044cd8808af7bfb1c1f5d08ab027408a37a113e2a104539d0089b6b0228c5,0x3584f68117e6664e796664e69666466642f823dc3f5d411768f08bb17e3e]) (by decide+kernel)
def stopd6_26:=stops 40 [0xd8abae046d8011104413200b82e41234f82e411f402d046824c4235f1763dfd0bb0df01c0eb0df0011a7980087fc09310ab0016e79a6d802ed3640176f824cbb,0x6c32ec07a0a7049c000bd1013e80043da0498803bb047c802b33313e40159823e53740143cdb0401763de40ab002fa558017d2075be1012ec225f103ad73e046,0x884ca55806cb2ec01dd983ac0364976d8e00bb009be5d8ffc42ec7fc0123e47fd317601114bb00d8a5d80]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 81 472 [0xfb827b8aa2e124acc70308bf080d8ef1c48308cf1e846997bef84678232c7a4bca08cf04658989089313328231c118608c7061186402442f817fd2d4770f4a5f,0x20f741ee0ff]) (by decide+kernel)
def stopd6_27:=stops 40 [0x312a0f9883125d80189247c8c4a62ec03679760021c9068a6200926f9f211e0021cf32570010e79c411326db34017600ef444cd216c00089989a1600acc34cf3,0x96c71ba01e8eb0d9f45d804632ec07ef47cfa7c5dfa0a7c07d000a71013e823c01e3ad11c017603f0659b642278bb004845c20d31002824820d380049b44f900,0x59cc9701b642380bb0168334f90cd7c5d80d05367d369802ec05a10b3ac01918fb9f411e01b1d61b253ed8eb008ca5dac0d]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 78 565 [0x9cf25f3dea358b6ab4ea9acda9084b26d769d72764d86d4b2d8f11dd2266d78db4d3c240f19b6df703286ba487e8818185f17ba127fc0bb43dc04f3f1ff14f30,0xe5929b63c2f]) (by decide+kernel)
def stopd6_28:=stops 40 [0x7a7d1cc8f61fe1fa5db708f6e9315601b7cbb08f09d0079806dd2ec23c01859f401b6cbbfc98bb00db25d806d72ec036a97689200bb016941f369317612e98bb,0x27248f80024a48345380024a4845d380053248fa0027248f20027248fa0024a1a27d233a62eca4d315673698bb6e34c5587785ea63e83f531763a298bb001de1,0x49bacf900dd248f900dce48f900dca48f90053248f80028248345380028248435380027248f000]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 113 485 [0xdb041381f5c886907d305f0be0f960be00f8e5f2520107c34717c907bf11f50be104607bb222a6a24ffd4081f0471aa03d782f8c6223e41e9de83d182f8157b9,0x34923908df7b8a4731f418611de411e60fdd011e63dc308f307efee11de0c47b84758411ce0ddf7082f047387430c239ce85f07]) (by decide+kernel)
def stopd6_29:=stops 40 [0x3239d95c34738c6570e7c4c8c1ae3313235d964306b8c6590d701d938cf250f8bb19d003fa7d005048e79005048e7d00509c27d446ef2edbb6217710504434fa,0x4e70c7b0f6821c7a8ad821c7acc1dc0f50d59808f52530b325c2cc944976f30b323dbc46f24d14929d827291e303f591eb9990569e61e6c82b4f674c8d1ce31d,0x2b62225bb7a8ad9761368b25b84ddc29c26c254c1ce52e12a5b84d92296ee851ca7147b8538c]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 81 573 [0xd90eac95925e426254c909f9f50adf0f5f04c14caa92be45e52ba5d295f25849652acb392d64b692e255973251818ba17cdb9f5d04d7a09bfe057ffdf440c4f7,0x20250886921e559132208a908b923248]) (by decide+kernel)
def stopd6_30:=stops 40 [0x10b72dc7b7a16e1be1b81ce2b61265bba985bccb85be2985bda985acc4612de6642de622f96e5ff50b79832a5bda9808f5981e25bcc0b72dc37e616e33330b7,0x2d5be46f469d85b8d784582354f07612edee3da748a2d4efc264a70e10b72d7307e863cc3cc3f431ec11e6065bba3032dc724a16f694063d560e496e60390b73,0x9d628b56fb1dc7e440cb7267b853a41443a7291092]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 71 452 [0xac121607a7048581e7c0f36076f3b076b048381d9c120e075f201d4c0e9e074b075480e8e3ea43aa41d0c0e7e760e761780e5e01cac120601c9c0e461d838fb3,0x8366c3683b7c7d07ff06b883681efc11fe07bf047d81edc03d981e]) (by decide+kernel)
def stopd6_31:=stops 40 [0x48bd2c66648f92c27248f550e025ab7f922d732778a3cd3b42b4b71b17428e708f146167a84bb7e96a3f220608f5144d3d0f125d15c0f51461208f50df1548f5,0x48364a82e456c444f61571112079382842ad7520a7048e23984a8439cc44214e12a62210e70952450411154710952dc52cf0c8f508de5ea36922f5c0c916a8d6,0xbaa1035ea05e903d837ea16ffaa023d466ea16e78ae0e5f044a7891f50584104456a0ca820892aea808d75d50104454ad42f]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 62 513 [0x83070913043d9d8489821dcec21cc10de090f020086702358487904318216c10ae108533b084f08211c10860c20cc105ef43081f2cf291b553d48203c9349b45,0x11461bf9088b0443808]) (by decide+kernel)
def stopd6_32:=stops 29 [0xf5c24ab11517d2ac40d7023545f42f4ae15711104413217d0b92b9705c8888245855d705c8246970888235c58465411ae47b5011eb6aa023d51dea16e8eb50b7,0x1c3c7719d2472ddc347e4f5245a999920d13e44e490689ea8fe48bd4f3245e27a8ee8fa27248f51390d12dd3cc7e2010fd2ddc2c804b708f47b2dc5]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 37 553 [0x3d08f70611e608ef0611d608e7208e30840ade3ea0917046184122e09171db2118e091315d94240c533]) (by decide+kernel)
def stop_d_6:=(((((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++stopd6_7)))++(((stopd6_8++stopd6_9)++(stopd6_10++stopd6_11))++((stopd6_12++stopd6_13)++(stopd6_14++stopd6_15))))++((((stopd6_16++stopd6_17)++(stopd6_18++stopd6_19))++((stopd6_20++stopd6_21)++(stopd6_22++stopd6_23)))++(((stopd6_24++stopd6_25)++(stopd6_26++stopd6_27))++((stopd6_28++stopd6_29)++(stopd6_30++(stopd6_31++stopd6_32))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 stopl6_7))) (LA (LA (LA stopl6_8 stopl6_9) (LA stopl6_10 stopl6_11)) (LA (LA stopl6_12 stopl6_13) (LA stopl6_14 stopl6_15)))) (LA (LA (LA (LA stopl6_16 stopl6_17) (LA stopl6_18 stopl6_19)) (LA (LA stopl6_20 stopl6_21) (LA stopl6_22 stopl6_23))) (LA (LA (LA stopl6_24 stopl6_25) (LA stopl6_26 stopl6_27)) (LA (LA stopl6_28 stopl6_29) (LA stopl6_30 (LA stopl6_31 stopl6_32))))))
def stop_x_6:=toC256 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:1309=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 280 280 1309 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=1309) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x9c41465d851c22ec28c1103ec28c34cb30a30860eb6014610eb0a30410f90a35c5d851902ec28c2103ec28c2c4b32c14668fb2c14660fb605828cfb185828cfb,0x94d0fa00d1b1f400f343e80340833c8034047c006808fa9c01a1f4011343e0034087d2400d0fa0a3ec5d851a82ec28c5acb30a3245c851922edd051976147e0b,0x102d0bf48d0c1de91a023f4034347d006860fa6001a1f4300343e8034c07d00]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 356 283 [0x16939a1016a7bad60813a840ff82287ee8f704c3409da8c1f44efa830e1181846074200d2f40c76209da00c9c3f416e97b25b86bd0f1c763b08c4aca1c142f8f,0xbafdcb98829a3253de13d79e6a9eb0a8a832a730b98173cc2ebcddc2f6593b4ea4b0beee983acbc908cf70a285dc0bb95aca5d49477d617304296b25075fb846,0x41753581f32cd59d4138a55340c163a1173ee1ee714a94f932e7aca1f5322d09b52354b4b6e5f78226082fbd4286d4eb13a617de130d99f4f5998726829ad350,0x2132a3c1303b86a1d72d028396a76ff875c9669b687dac1a184a484e7bc287117dcf70d351d32c1ad9be9ada13a3de85050e199cd297f039a]) (by decide+kernel)
def stopd7_1:=stops 40 [0x6808d1fa31a023f6134047eb405c0fd0896808fd680881fa156d011ea90208bd84d0bf13b685fa26868fd1889a1fad02183bd8340877b40410fd5cd0bf6840bf,0xe5795b8629a33cadd3e4af7130c52dd806299a99e9ee66a578d98b594e11236608ed711045ef6685fa8685ea8685fb4245eb4245fe618d0fbbcd0bf0f318d0fe,0xe2a3fb00c50867ae0c527c2043149f0c50b12dce9c7f4856]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 215 288 [0xc136c098604bf02b3902af81d80bd58825d87d04b702b18d7c4ac04b37bea9ec3502b3bd2c71ff296f0a08a82ea547a0f98660ac676873e0ac628829af82aea2,0x70056b0b828e7a83d4182ab84210153c5f4bfe3efa0a96a88053f1ee5f486dcd44211021d440a7604355107052b47ab0486dc149c8765829583ab409be40bc4a,0x11820182e01ab7c4084519ae118574d49739e4b708c5e82b7adf481056b5bf1cf6380ade1]) (by decide+kernel)
def stopd7_2:=stops 40 [0x402409c0011b8fa00203d4fae5d841f9c84123f390d097dc8404309630e420225849268be249305f302492f8612497c18a2d64be20c527dc6c7f7191fdc5c7f,0x7000424ba2c0041a4e8b0010613a60580084e861600213a2c004024e12160021380020e5d001080d27400420309d300021027430008409d084180fa3c2101f40,0x10103d53a006725d00339087d04080107d240020c2540040589e400cdc41f49001e109524002012]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 335 348 [0x53da8811127ad06e25370a893d7e942a2eb0c0c04c3420c3dd7a880d3a80c5d1ed417515a8e16a070e382e9d3f64b65bd44704fbe0a101fc25d0907a8421228c,0xf4dd428466bccf72a74c31626ca1cac9db8c60ba64b3de39ac2e684a33dc97ac2e79eb293330ebdcc38eb2e601ca699403c26b5d505f43e67a098b58a620e318,0x1308cc4f1342dc35324cc6d0f410a625d3509f58974a103824af35e60b1dc3629989a297df8842a4f40b1f82cf711059621214827287b9b578ca619b3dc84e93,0xc038874230b5108dd48fea0b1d296c]) (by decide+kernel)
def stopd7_3:=stops 40 [0x404309d300020225430008089d001013027402508089d001011b25400f080895003c20227400402089c005c20fa002020daa74004103e800808413a0015e20fa,0x24441f400402dc9d001a32e800d1823e84ec0083e80080d33c8019d883e800b197401108349c0c0088427002522109c004421b27000f22109c001010c25400,0x2ac008049c00091100938002016e4e000d1823e000804693a18004024e804a10093a00201364e801e10093a010841f400402e09d0010088274]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 450 388 [0xd23f2d07a1266984e1a4120b37e9b6689df86904fa16dc11b414cc41c1a50c0c51b59dbfb9a2f213ec691fb70fd05d2e76caada1af4a1ca8b50a4e0191feb287,0x119aea0fc687948188a2f4035e9db9992c41f4d14a90fdf4a1c0ea5b9a655abdcc324ca01bc694531527ac9d7a1c41a2fa2298af09c93a4f5861c631061c73e6,0xe7a01ea21d8e21dd735054a5d4423750474f8d0b71efc0fea0eb041f81d5442d237432cf49ca0b366e27c680a3680cefc161b281cf8d0b708cd6318b5a42286,0x12a76e1438a7327b52dc4dd7a1c3976a06ba7533f4a83956c96cc681e6929bece6d4272dd3a2c2db3bf20a45aa7d03f451b59dbdbfa832870aaa149c3d3bfd65,0x2116a209ca47c8ee4648b11892d4d7e85370a4e8d88115214de39efa6e52264bf98f8fa6e072894137e8510517d77043f4]) (by decide+kernel)
def stopd7_4:=stops 40 [0x30008049c001008e27000402289c0508010093801284024e000804d93800784024e0008041069c008420127000402e09c0448010093800201104e000805d138,0xa007841c4e801e10513a947841f40040659f4007c441f400f083c94e801e101ea9d1e380107d0010106693a002020cc274c00080834e8600101069d001008d27,0x4a10713a01284144e800810b3e804a1079a9d00942372747960041f4300086c95001071b27421b603e861c0083e807a107c00f420fa007841a4a86003c212]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 508 443 [0x918990f449a94fa63e19ed2645b21a3b8510a9e48a9482d1b37284c4c7213f47325e54f98fdbd42762d64d2fa09b2e66e5d4c770ee923f99e9acd4d0502a286c,0x4231147712f4a4e0b3624cc8270487f446e209a910909976ad621c33985f4d653bf0586c25e40de903aa6166fa61b50989104e51823b9333afd055651b10a899,0x821a2f28a504eb4adc90927286546966243f51b162a34ac7220b0d94370a1905409b7f442c531c770f6903f3d484281444546c63822332269220a8414477285f,0x13a24f7d65359dfc86ff68514a192528d66d0a29015ac114412414eadf240ca451481f9208f7d6510f1f8460eb4af0394521a3722d651cfa7a4855ad17328275,0x9275af9a09153208749445155e47e236d29394032eb0a5915e8f4950e1b540dda07535903214b208d614fd935d4efebb48190a59039e75a27df8ba774e69072a,0x47dca27aca29822053ee907cec342b64053a08a225217597d10fdf8460eb46e07f72de16855c82013ace992894395d14c29ae9342a2414d53a887c8be4823a2f]) (by decide+kernel)
def stopd7_5:=stops 40 [0x4fd107d0011e0f8009f65d001050c27430008289d620020fa002ce20fa0026a5d0ee80107d003cf107d0031f2e800829813a17f0020fa0019a20f80019a20fa,0xf0004123e800d0974300080ad4e84262e86084c7d001098fa0ff1820fa18004104eaf00107d001070d27430008389d3a0020fa001b220fa002b25d15c80107d0,0x20e08bd002ca20fa01d841f40043c41f4014083e0028107d00102d67944105d008820fa002091]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 534 412 [0x7870e83a5851e62310252663881d0c293212520fd60e0fce01f8cbdc11d12d914c4dda556816f3df803f18508807df1387a0fb6d656686e69c829d51e816a6b,0x3f06a09df81f871cfba07f30100e4bf88401b599d3ef53de0fde100ffeb61ee0ea612691479041fadac07fb080e9e01fddef5147901fcc03f7900fce07d36bf7,0x79325fc209c20f1e075f04118207c257228f2207c703ddb5840d903c781d6c102e08135451e4080f2080b2131907d703dbb583c58741d5c28f2d188107f1c10,0x78212c25b225b2108e35841f80e526a2f28210c107e10fd020ed506a3b1c4ad083714da16e6c4841783080f0bde820cdacca9082b54f78405820bc1056100f7e,0xd086b16e10ce083300401840ec606bf00d160a20291a4f688267210c60217c5f085b042b84b64214c2672108645fa0d45b12d90767099cb66a2fd1680a741042,0xf0076f13fbce681fa993df843d8f70c21ddea3dd1b468d53da47ea0d411d0db35003b589d77e18248d1ab49fda8efb81f8439821bd1f884298211c83cfb84159,0x21c3ecc681fa752add211634687a687fd1b466d535bec7c7bf03f10044189c7bf0b1f9ee8da043f8439ad03f4b241dcc7b823a566d036cd119ad041f895cc73b,0x316ab04f410eb26b36a529a064487a81e5d6e236233680d5614b6871f10e95a35296d03324100403801ddc23df8111e43fe111602]) (by decide+kernel)
def stopd7_6:=stops 40 [0x1627a884982bc424117ae3a3f8849d397e594083f4b08247e961a12fef16107ea7f962fcb0d1823f4204b083f521610612d107345f883982fd808397e3041cbf,0x23f42ac4703f4c64116a3460ba1fbd84023f4c6c117e63208b71634892fd708046eae1008fd502021fa90a10bf1151040fb0b91040fe483085b84088046e8804,0x170804411d11510088272172201104f0474e07e84488e87e86f88047ea45822f466c40]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 188 368 [0x80bfe3d005fb09b5ea17b82fb835e87005f3044bbd05eb044983571a0bce10ec323d3a5b708c178c795dfbab2db97d765415044b9d895844983950ed47887282,0xb1dddc1b0debb0c1aac8306a7279ec701a4d50d834790032793293ed0fd3d0192c0c86103063f01831394994d663c189c20718c060f54360c0e481b6fe8301a3,0x7137a994844f80c226c0e06089f078f0703044d838037f884976ac1bec3e837bb9e404bb01bbdaf827a03758760dc60f35d881b1c2]) (by decide+kernel)
def stopd7_7:=stops 40 [0xf105e847ba107eb8f8fe2b268bf182b25fa81050fd135305f8c1352fdd08047e8ac822f7108047e89a822f44020f13f4c7c117a2010fa9fa53a2011ea63608bd,0xdcb7c436e5ba80942dd408207e8cea8107e88241a27e88245767e0d0b9097630904bfcc202b4fbcc2081f639a3f879880ad3f83cc4103f9d0834778c7420ef08,0x31d717618e40bb0c70b12cf90a0923f1c947f7231fc6dc917ae86]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 212 456 [0x42f055840590040384de908a703f99045392fe2f05583f79003af833679eec301d5daf827a03a984ce901d2daf881dc07471dd2045181d0c00e7e028145dc0fd,0xf22f8f5611664107e66e5078f0837028174b708472672e8756115e083f20e105e3d2410105648e994ec7fc08236be0845584be44103e12f944b82b32090101e0,0x411b401822e0b758792dea0461835ed441806d18111e0fdf3d088b045fbd087b068ad908bb0045b8301f7a81847faf8459904578219c08211ccdcb39b]) (by decide+kernel)
def stopd7_8:=stops 40 [0xa08f54858214f50c7ec5d863a82ec31c5acb37291ec31c917218e48bb7271edd06397618fe0b9c418e5d863c22ec31c34cb30c70860eb6018e10eb0c70410f9,0x5047e84282207e84282e87a842c22fc4ec214bf0854468fd1810a88fd0850860ef6010a10ef0850410fd0855c5f842902fc204214bf4810a60ef4810a08fd2c1,0x30214a1ef88214b70850468fd1810a08fd0850470f50850450f50858408fd08505c0fd08908]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 222 561 [0x8bfe0ed205dcf9102e3af848817421068107fea397208632de18df4a18c0e3e3bf23182138efc880318f8efca18cd72f8e0ccc60ba0f6a0b84620178e20dc7c1,0xab8e0b8ee10649ae3b13cb7a49e29bb1095871776f04d02b1074959542e1b1021ff17413b10dcc88be3c01317667c231d28815d441f3e85f1e2004d6beb8145d,0x2f568d7a99f0d71d88117]) (by decide+kernel)
def stopd7_9:=stops 40 [0xdd02f9cc47f72f1fc4a5cb4b712972b2f44a41043744a42c4b7487a257842f62fc215417a10aa0bf085245e842922ff30c0853eef04297ee8214b70852860f7,0x28143f4a8cc17e30a8cbf04a0a5e822a32f540c117a53a0a81eae6a08bd19b0540fd0aba1c0fd733045ed20540a278b81503742041503741500b13d5512a07e1,0x153245a8a9922ddce4777371dd40fed03f04949503f023e817aa]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 166 563 [0x87024c34f550d304f48c36243101c38e0ab1218cf7057ae1e8c62408775c53144b4f17fea24f109bb94f34fb8a969f9f049e0293a80fae085ba029e051704517,0x10242367a10987ae214c24c4f04c2a5fc3ab55158242e83891c63bfa6d2b40958af65]) (by decide+kernel)
def stopd7_10:=stops 40 [0x707b8c2ce0f700e0d1f401c183e9800707d0c00e0fa00e0e1e417e01c1e401c143c82840383c8038047d4e00e0fa00e021f4900383e8b0070790a9a82ddcec77,0x1201c1e401c1579e4a0e01c1e5d9c17ea1c17ee0917ae0917ee9c16ee3c16b89c16f09c17ee02183bd8380877b80410fd5ce0bf7040bf2ce0d1ee59c183dd816,0x1c023ca7007079007010f24801c1e401c0b09e4a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 390 566 [0xc17504a5b84d02c4fde5baa8e944409351141108a08e90449c621602698ef5258548983ad1b0551046235c733a8905a8545075a360aa208c46b8e6799466b12,0x13537686313bc9fa6217ab1041aec22d775120e515845a022f51e83926a17a62030476a21017dc94d0bd311e828e228bf881621d45b293e751326078982c77dc,0x914359a57a11b2581411d0dc711463a511074d454983515445047484e5e313a4984627fcd354c4a67c0359f04c10d5307528e3a7098c64a6e9e96f4a93b4c313,0x9d53961bd442c9f583bcb12fa32653742364b02823a1b8e660a2cba890aa8805a42]) (by decide+kernel)
def stopd7_11:=stops 40 [0x45ab8245ba4f8ef09c16ee01103dd274777010c1cec1c0439dc02087aae705bb8205bb80840f749b1ddc24c96e92ee0b700e0d1e401c183c980070790c00e0f2,0x9d005438c274c002a1c9d0c00a87274015021c9c00541072705802a349d1600a8c274c0b00549d0c2c015274e7e3fb9e8feb86049f50b044ff6705ba8705bb82,0x2a207d00541082740042421f40150589e413a0151e40150e34]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 324 566 [0xbb6e12760d7a1c024dc71812668e0497907b943104bb8740253c817f2fa209730ed4b612de096b04b389601296096302ea3a83dca184af8b6127ea82083de5b7,0xffa12e6096b2092b079f467c249c184b3909d009630460a1d5e84ad8255dea0c3804a980253c071188252c060b094725e818ed08143a830943049f907ebef220,0x6b32a6a04cb8264c131e098b097bd4d7503f704cd9eafe299b18cd6130e09830184bf97b9262c9cd84bd83dbfbcd3a86cb7d0207fa8a38a3828750612ee1402f,0x7e3dc57a182e43109bb026d5e049b843bafdcc69026dce8132e5fcc79026cce86b09af04d58264c134e3dd0e991213460e13163de874c991dc267c13160099b0,0x98b0127e293db87e89d09d704e99634273c12760c09bb7a139609c704e18413]) (by decide+kernel)
def stopd7_12:=stops 40 [0x40151f400ca4ba00a846cf800a1a5d2c00a8e264015643e8042547d00540882740058c11f40150699e41ae0151e40150430953000a8225401502089c005ca8fa,0x365f9e9962fc076547d0050a8fa00a85acf21b900a8f288a8ba00a891f0015123e8010d974a93174e802a3e80193974015783e002879740155c3e9e00545132c,0x7a638bf84a871fa2c60871faa820e3096b05410725ab950e3f55101c7e965448fd2c4]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 284 571 [0x6099b0826fdf8bd109e3026cdc09530877584cb8094f14f40cbe909c3470277c81009930129628223f0c251c54bd1013b60c365ec84df8411b40131e0250c503,0x3a72518508c413de08c81240a51881a8875235a4604f98e30b1c09f30823208908c40bc604f7843a91ac099f029d404ad8a7a12ae7267d0278c184f58279c13b,0x97314effd1e19027fc21dd613be026bc130e0c25bc51d39096b1409fb0613ee23f026ac1306104b38a47e0d4169d447e18134e097f063b50268c12f62f84af8a,0x84133e97099b7a04cb9013264084c787f41316404c1bdca2e871c7504bf814edb888d8804db8412ee291f86293a2c026cc20]) (by decide+kernel)
def stopd7_13:=stops 40 [0xf1d0c7f7411fde19496eb0c9cb7511385b8e6822fc58c817e2c60821fa39a40bf1cd085f88484307788482087e884902ffb2a1c7ea85438fd544871fa43638bf,0x32307d3000c8fa180191f40191c3c9e006479006450f2580191e4019603e804a647d0064d8fa007991f4019203e1284777451dd5120d13f55121173f55122bd3,0xc8301f4783203e8006048138001b71f400307a9f40191a3e80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 397 617 [0xfbb3e8280c0e9a183b40a3813e68e04f79630279c7a13c60c3804ed8273dce1fb14496e138e0309c301804df8309bb7a1c026dc826ccffa8ad2e7d45699f4542,0xb052380290c22da028fdea106b0c0a3b051b828cc145e0a2b080a277a144603d6140e1021c287c14360a1705098283c14160a076b109ff0209fb206c8921fb84,0x29edac0a77014e60a5f0529b586145e0a0b1ec29bc3a75a0535830a6705318358052f810a4316c91a5014b60d0835fa052b8294c20a2b0149e0c288c7a1ac0a4,0xf42a2c14fe0a73053382a9c02dd0aa320a4b051b82a7c15360a9705498385118f78509840db854780a8b1e852b8291dac28cc141e3d8e85438b340a837a14fe0,0xed1e854782a0c051dbdc287c138cf2dc744055f838601853b829ac2fe143609c57cb71d1015760fed44202ea3bed40e156e0ab30557847b850b82aac08810c03,0xafb7b1e15ee0af3057782badafd0adf470281c158ea8818f0ae70571802b7c15b6d7e856b82b4c02cf372c23c2b3c1596042b1c8157f5fa31fec2b0c1ac0c111,0x15fed68484491a40]) (by decide+kernel)
def stopd7_14:=stops 40 [0x64c86160019321830018f21df0018f22c003604c8b009419322c003364c8b003c1932001901a4e800640613a60003204e86000c813a001901c4c8006405132,0xe80061c693200187184c98000c3932180030e4c80061d8132012830e4c80061cd932007830e4c80060439300011618f2001aa18f22c0031a4c8b000c61326058,0x3103e80060827e99000c104f5320015e18fa001365d0009b087d040800c7d240018c254900063899247800326400cdc31f49001e0c95001472]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 621 704 [0xd2010ca3075e2709a189b12db0509a2af9b1f730e2f585ce5be687286859b64cb6deb445baf59384df3439309c57c47bd6505364e137cdd6726257c126b9286c,0xa511c6086c55034d18836af88287f40586d9e4781cb9884506a0860b0da2650b1e0718c1b710bac1286b8e218c67a106bf6a4e131c40603ad16669108154289a,0xd050e385358bd13a68a1c27eda651a61a1accc29309b412d85f6a14358bdcb9882fa50344f530435942839a28efa33f63f384ddca14f73d6574a6be1aca068a3,0xd19e20682138db850e18e8bdc0c4857c413afe5b850e228bf8bd041c781cb981412d291058e9e821ee01fae9e265ce3ca1ed3d4c56e59a81010f782275046796,0x7fb28c710af8e66838f05027e1182ea3a52d8465b8226119ec715318c2816385028c61266b04f704848f8e1a66b2885168a8114d6865818504fc5f6913d24d2e,0xa1196e0b1dcd5b1a85b7451883d7508b5082a0da38cd7508b5028a2bcda0a80a144d68581a0418f0b9e614450a21475a0d9e596224d3a536afc]) (by decide+kernel)
def stopd7_15:=stops 40 [0x72c0019320067618fa0049e5d000c10c254c00060895000c10e264f00060899000c10a264b000608990094182274003046c95003c18225400302089c005c18fa,0x90094181274003026c9d003c181274021063e800605c13a00181104e800605d13200181049a640024431f400302dc9d00985d009808fa13b0018fa9c003144ca,0x16003c19225800f064ca51e0c7d000c1967d001f10c7d1e3800c7d000c08d27430006049d000c08e264f00060499000c08a264b0006049]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 598 791 [0xc031ac836806a0633810228e20dba61a19eabc9d61a18f84c322c0864380c7b1ac529d410ca335d4a4e3d064382311e81906418fe1dcaa5899fa06a1b0463043,0x58267e2048f419660caf028142419fd45230d300cab7a5506538328c08064f8631130d0645823105551130326c0192e406498630323cb58d454cda28c418d464,0x19066393a19be3726cc7fb0cdb58122066b8334c18fe1d35df234374efd812199e0ccb0198e10330c6c8f0cbf7a02c746a5bc7032cd1c0cbb47032dc718195e3,0x1a360dcd8068b80344c295f2740d45ad1efd8f1cb62490d0f6bf63c32fc1d277c342c8341c1a06a819fe033ec02c33dc08679833bc19d6d60ef8db2c339de867,0xee199eb7360834ec9c36a39f55f0d235b8665831361a6e8f00d330cfc4d35f24790d2f0af9ac343c20cc77a06958349c1b00c8308ee7b81a46d620cc37a8347c,0x349e2a9af675fb1e19e610c87356c5724e18f6ad2758689a3c33bc6d06a58351deeb0d437ad9b85aa2c94b599da218f0ceb023a0a034fc3507d1bb68d9f434bd,0x8835ad51068db5823b84e2cf10d61b0cff7a11981a225d94021a2eccd419f60cd706b38361ac60d5f06ad80d5702ea33ea3ba12be1aa60d4f6b419ee3619a61a,0x1a11847cc7d271895532316888242636935d446be47b26d0d203ee1a16362059b0d7347a66da066a21f78683867df69af91bc8857c1cad10681bd035bc1a4e0d,0xd7f06bd8427fac427e119ac35ec8cfea2f68e76d423a64490d7708350cc]) (by decide+kernel)
def stopd7_16:=stops 40 [0x4a0db93a3cb0018fa18003364a800638d93278003364c96000cd9220cdb01f430e0031f403d063e801e0c692a1800f064a801e0c71327800f064c801e0c5132,0x16831e4b000630990c58003264003643c825c0063c800629813258003604c85fc0063e80066863e804a0c713278025064c804a0c513258025064c800610b3e8,0x5e0018fa0018e1a4c86000c7132740031e403f063c9e000c693218f00064c8006b879073800c79000c50c264300062899620018f2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 618 864 [0xb49d02ea1069d9a2d68d7c38fa6a4eed452c8c70d499ee4d71c46b5533fa9e1a2534d4356665954ccfc0a790550d699b24a8a519ac4fc0a6901a86acccf26b45,0x65b98d3db49f9036267b990da86cccc920511412268b81c9461435941308c4ff5945d9a80d49a22414d9e60125eb3506a3a5eb24da9776935206acd0f2502a08,0x5f2740b10cffad16b46bfec7d4b25dca103666749a989c94a3358a627e5dca1036667b931292872753596a0fb68461b122208a517284f63f0f935d446be47d4d,0xf7e71c22d4186a268849f581bf2e9ec160951373679b74a194f34565badd0b39406dccd12144408933169454169d4286b058ea3009a9f5a258cd436668a90a29,0x2914cf789227982ea3a084624ad1544edf72885ec8a04e29c1e428594f93d619b6a468ea36e169ed2e9093a8af8e981c3223da1145fc9305470a6b05264c0e09,0x9f71d3d9c6224cbc25470a6b04020734fbf3042968afb4480927d6239647d82d208cc0d0bee3a84bed78dd60901cb22498a993822964488ea29a4c813d43926b,0x52298c98c60823a8a6a1204f50eb9aee4531d1264f31d17f1085aa5a54bda2c8d0859595a39863c8a04e79c5e42853d30d3add695aee16bd69ed329014c630e6,0xa8351d8e16a5baa875cd9]) (by decide+kernel)
def stopd7_17:=stops 40 [0x38cf8002ca18fa01d831f40043c31f4014063ea2062e80440c7d000c48f8001891f40069cba18003056a64304dc0064c83262e86064c7d000c98fa0ff1818fa,0x8227401156089c005d58fa015881f400964ba004b210fa3d5ac5d005132e8058ac093801584acfa001c668fa001c660fa600038cfa180038cfa001c608f8480,0x74c11f401454ba015a41d402b483e82d40563aab08c97402b043095300158225402b02089c00ac]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 533 676 [0x6c059f8508b1bca4072da3d90e572be17c394c46f21c9e0e4b082f5c2058da4b6215f23c90bd3059d82c2c17c288ed441c8e2359235941c8635805e786a161e9,0x9f27e017bef70b430816265e827e220830e4f0721806a161290dff071987507318378c1c2605a0e4b1ac10872f80bef41c76a81c3610e0706f5906b9917c102f,0x85020559a379cfc4fd02896242715e81ceea1640e737b880e6f4b121cd60c5ea02f8dee05a390162e0128590aaf12c483504744161e00e670667e084f504410c,0x60def2050ea1680b1f08205f79ff0b23022be1cfe0f6449113f09ccfc44329c9f805f5bdc2d3c2073d9062042add1bc942c8813dc328c17ce0b4b058d80c2c3c,0x705821d162d82042dd2f7aa88593881dc3796bd10e87026cdea3a0c702fdc0593814802afce8c821b11c60874184188cfc32ac17e60b53058f9200abb3ad21c1,0xb01d3e108803a9cb188110ea7540c4497201d461085503a7c21020412bc55f8c5ee29d411818217f1130c8a7521074dbda83535874b9074981a88110747810cf,0x41d56011f5075991b8462d694462045ac11efd451c0eaf2a828f7ea204200ea]) (by decide+kernel)
def stopd7_18:=stops 40 [0x75b00055675802ab047c807472ec028c97603b563e8028ac7d44ac5d00ac48f8015891f40062eb1f00145cbaac98ba010ab1f402156049d00ac0882740074cba,0x67d857a02ec2bd007a9f601d3cbb00a0554f900e9a5dc41552ec00aa923e403a59762aa98bb002aa0882720096cd1b6c0012d9b601d24bb004b6a327d802ab30,0xf997615e1ea5d800a70f53e9007ae03ecf200f53ec002401ea9c80dc1ea7d801cb407d80403e]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 335 941 [0x220151c0d1a8c851084095401a041ff2a8213f4d347153ee27f2989fa8e0fb951c4cfbd494c50274406718815fd124cfa6d308c13df4204f713429a2650550dc,0x1f31c0ea47e297bf1f351548fc0318c1a82d3a0647e26952afd44689208997f3e9032c711e871c2a10c67a902a39efa5b81943d47be0a38544bf51ef82055108,0xe239290340991e0714ea4787196a4931531040d323f3ce5799624a0515410d00757abea07c2c8a3c381825b74a2a87fe39ed4efc527443da9df80a750d3057bf,0x4b9252621080c4095]) (by decide+kernel)
def stopd7_19:=stops 40 [0xae7dbaa80dc7d848ee2ec068dc7d1e41b8fb0033e80fb091405d848a0dc7d807532ec028d823e5d440203cccdd017600107a9f200107a9f601107a9f20072cbb,0x110272017203ec010407d804016279a43c80eb3ca3a5d8075b2edd640203ccced01760371c3ec06e287d9edc5d8009b8fb0033e5d8019fdc7d80dc3e67d80dce,0x42407d80401a6799e4480f900110184ad80008812b088301f6782203acf04407d8004]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 246 350 [0x4dd078180eff20efb2753e87e8a1dee3d23c3bdc7a228779bd1223ea8039ba41e9b8a3c39ad031c8f48cd65181d01c3bbc090880b1e1dd6a81ea210aa0775845,0xc203c7d1fac0acb26720a23d07b86b0f1b0563804c3878b8f43c0c1e3623c47188530f171e883bfc21df60edb078988f040f0f0785a3f5882752907838110e8f,0x1e661078fc1f433d0f2f083cac1e46d628f0f1b08100e47879780f27076984438887959077183c9c061e460ed754b788c484ea463039466b35a48cd61181c2b3,0x1ed466b1f4b390e]) (by decide+kernel)
def stopd7_20:=stops 40 [0xa3ac61e40759e4070fb3c80a1f67901e49f600120389c800480a272781203e404204813900088204e400241d1390ab000902721220901f203402409c1e0480fb,0x405d802480f9004901f600434bb0080434fb4098bb740101f61b280bb006565d80f080f900a3e5de20080fb0075e5d9e7a02ec03ae97680a603ec5fd01767901,0x76407d803a52ec0203a53ec028407c805080fb004325d80404327d80402d679c4]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 321 968 [0xc1cd607e225280f4b7a1e6e0384cf21e87a58287a3a3cd4e51294ee3ac3d0c0879f897aea83ced5101c3d3741e6ee864f6a0ad4cdcb08f483cbc133485f54787,0xc920799250c999666593587b180e6b03f014d0d999a40f334eb0fd0e90f5f07ad88f43e4e8a4f727d61eae8f3dc3a2129dc507a9a3c3cfc1d11927771e8a43d3,0xad843e0c844938bf81efe0e803dec1eb60f5307bb841263ac171921e7e40881ee635e4607b79099107dc0f67083d3c280f6b087b9afa310a918f0f676ba885cc,0xd2f49ebc607998140e65f9474b3ee223f97e5049043e2c4e74b3ee1ef1330484c1284060a0d3314882e8601f0e098a40c107998e502bfb049ad4cc731c0f5f07,0xf6306223f0972410852e481d4480c87c993ffe9dfcbb3e8a5d93bf40a65e9105df403e3]) (by decide+kernel)
def stopd7_21:=stops 40 [0xf4bb003525d803b12ec029084c9f40030cd1f60030cc1f6c000619f63000619f60030ce1e60030ca1e618780bb3c1865d80041867c802ad2ec03af9762ca80bb,0x63ec01ed87d802232ec06c2bf3ec06c1a93ec01839760361569f60085f61f400264c1d6c0004c9d600264e1e602504c9f600265b1d600f04c9d60026411f200c,0x502209c80140ba26200502dc9c8d780047c80154812700361a3ec600d87d80d850f3012b61f60363]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 413 366 [0x5d4480507df877d0e1f760fb707d983ebc7a1f46d61f2e18c0e1f560fa72407d1841f3e4224a8cbb87f43e6c087cb90cea04ebf63c386b3dd0909540b2702605,0x540fbb062e887f38382127747d0fe307ef838bd61fb60fd7078f0fd3062dd0fb707e783886dfd0fb307d59026b0fcb01f860faf07d380f9b086b0fc70e807e1b,0x841a18f100b08401c01ffe10b5821d4d67188401c26787f7815190962006f440c70438e07ff844243fec1fee12121203fcc01fde41fd65ee2d60c7d443a2d69,0x2f207d8e7a193fbc43af6dc406c18815841c409c0204614a04b387bae3cf63c41c407c3a24bf5080db59c6080bbd121d10130807a3883fb9ef82100b4703fcc,0x827877a83e8209610801877422d208238410c1afd3d0c5d10207e0e352dc11081383e6c203e1d3d8f4ce1ffe102347eb4207610377bac40cded40f970863d201,0x3e64411c1a3620ce0418c8387cf8f7c2764417c6b10437a082d8415c1b3d34105320eaa0]) (by decide+kernel)
def stopd7_22:=stops 40 [0x1e1495803c28e26600f0a2899ca3c28fb002832cfb003e228fb002811a4e4600140939002811c4c400a04513101285024e400a04d93900785024e400a05c139,0x998bf80147d800cd147c804b92ec04a14713301285144cc00a10b3ec04a2ad3ec60014d92b0028e364cc536c07d8c380147d80f428f90065a5d803c28d25630,0x18005056a66293176305263ec00a4c7d87f8c147d801470d2663000a3899ba0028f30028a184cc600145133c40051e600514c]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 318 1047 [0x5f1119acf0b26d2166c420c1ce024fea56b4f7ccda7d041fc1b173446b920aa620f60d883b83299d659b9549b420e6106f7bac41adeaf68acae78c92db9b0507,0x212e041bc129807afd2934f90e2126108f21073149b387ae3c52d5984eb16bf45534c6a4421deab68ac864422c963563d3af5862c9a6872210e106b5a6b3d904,0xe215e433fd33ae3c31d910ab06c5ab25910ab0ace2410a707b1facc34ca24ab711910a3084d8424c084fb5ff526772212e0423c5f3ae9106f14988cea4426c0,0x116107f08638430c95a09d348cfaf4fba10bf085dbde216ed6cfa4cfbfbea7b883d933413a1913b70d910b3085797b8f5d22250d3329042cc97f527bafdf34e9,0x4caa8209d44f5d221de10eb008738be21c6eba43e995d448748d0be3d44ba21be0436c5f10d76b013929d4e4433c3ef10d36b1d164432def0433c219674428c2,0x438c21ae1e067dc432ce8869842dc084184309a5f]) (by decide+kernel)
def stopd7_23:=stops 40 [0x873499960010e613360580043a6630b000874cc204b003ed21600612b002ca28fb007ae5d8010f147d805028f90043e5dc4145d808828fb002891f2009acbb,0x110fb2c0091f2580123ecb262ecb004c7dde2c00fb0043a5d802a52ec61600d92b1872c00fb003f668fb003f660fb60007ecfb18007ecfb0061a5d807612ecb0,0x18001ab3ec6001ab3ec6af0176786acbb007b25d807632ecb0010f3ecb00507d96885d960]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 418 1012 [0x7b72147fcf7ce4a7d10bb215ba028827be0fabfc717a080985ee087991d4488e1243100f140c5340a383917abdc2a3a6904e8e44187a23a6911022f70288420c,0x12f4a52a8bd29424089b044d83ac110708819d10ff0742166c43ec1c5c2c8b13621ee0e16f4248bda164d9411190484606082bb39040810170a623259042fc09,0x1f61e2a52b9361182dd0385bd0522964a11ae3896c86b55359854a5d350d898e4a5f2221e04213622461684447c22360d8885844445c1d211130704221e110b2,0x9899fa44447c088380d8ba3c3ca4f2aa088b810ff009d448251220447b81a112f0895bdc270d9999fe41d41ce4250809c548255217d9b9a064449c0811132be2,0xeb114708450c227e0e90b36089d838218c10e031cd7cf482100eb01d6086cc9a525942c7fc1f4393ec8ce226e11332e167dd0809c3c824d2069]) (by decide+kernel)
def stopd7_24:=stops 40 [0x9a0251f629a01b1f601d9cbb14d007b27d893803075b01270075805232eced4017624ef001e624e0251f624e01b1d624e00f1d601d94bb0035668fb0035660fb,0xc7d805252ee2462ec0448c7d802518f93dd005dc64c5d808c98fb017231e6032463cc03b59760251ec9f6300466c958c3808c7d807692ec01ed97629ab001e62,0x1314bb001aa08f90035a68fb0035a60fb60006b4fb18006b4fb0035a08f900a4e5d8010f8]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 320 1106 [0x2d621d327aca28dc735a08c10f53d02aa9982143efd410450611849942d44118287f6914b5a00c4197ef98e6b41183afef9106ba850308c482311b4091b11287,0x1470834823393401d41a823efc711f7c97c0a8bc9a57fed94e8501d63a6d00eb1d36816b10c60746b74cdb24744534b7e9fde4678205310f58467a7be15218c4,0x8429ee24082b1f208ef50bd0c82dea4ab5acf5a03ae7a4bac445bd444b05aea2141846327a9a5c649ef9a9a4b189d3108513ec90c10e9ea60f2697d92027a680,0x298]) (by decide+kernel)
def stopd7_25:=stops 40 [0x41072720170e3ec0101c7d840801c7da40038c256900021c9c8008b347d8c001167d80941167d8008b6c7d803c1167d801972ec018797602506a9f60092cbb,0x9c80043b82721120010e4e40022039390ab000872620024410e4e40021db939014810e4e00421c7d89d801c7d804438d272300221c9c800838c256c00041c958,0xf88e3ec00e0833499801c106613360007041a663000e0834cc0021c6939180010e4e404a04393900087364e401e04393900087041a62021021c]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 282 726 [0x711bf08a1b7f4046fc3ac5ffa8814157e2376d6080a2346d60511ab08cf82808db811b308d7abf040511ab217f2820469c902346119f6b1207dc0a08a2142bdc,0xd63b88ef8476c7a2108c98475daea3febb34757a8436e1a2bf11d3070b7f0df40473c1e5a8396239616bf7142211cb0bd341418fb6ba2c471c01edea2f711c30,0xbe12847dc23e63608f7abf0b8b0be32087735823bef42e1d294888df85ad1ac47ac84dfa170611db08e580479c0eb9a24478c3b8bd1082b840ebf42dfc9e9942,0x27490b9f085fb910d03e824167412070901840eb4188ff83896e173692e5023f6d6172e24690b930f7c85c7b5]) (by decide+kernel)
def stopd7_26:=stops 40 [0x7263ec3fc60e3eef001c7d8bf801c7d800cd1c7c801c2167d8094eda7d8c0039b25639b603ec61c00e3ec07a1c7c803c38d2563001e1c95ca3c38fb003832cfb,0xc0095a949f667f80bb3c67e5d800467e7c805292ec00b28e3ec0761c7d8010f1c7d805038f900a071f71071760220e3ec0121c7c802438fb1c98bb183931f600,0x5160f9b098bb0019b60f900ee25d80b00b727202c52049c0012b306d8c002566d8076f2e]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 312 1131 [0x6b44dd5f675efb2bf4ebe424121300d38069c23ee5fe453bc7c89098423ee120f01b0127b96a23a39d6c04f0922afd81943b74fbb0528797911ef30725390948,0x118487c034e121b2ef2200bb7fb20711ff0bc4e268069dfeca0485ce8034e5e6443f3cad62286dc069cbd48878793d5ee5004f801dc23a39d6be4805d8e3653a,0x1263fa90f71207022e735f949af714eff5224065d244068489d5f85a68014704fee2abf2029f71161c024c1a55f88fd8474c17d769812411bb5508af9fec809,0x519ad023d8f46c1235a5be443ca48877fe4141ae1229de664482c0b3d5c6457c48cc003ba5310032e7ffd0f004bff5faf4122f08473c06b9484032abf0122b08,0x18e7a0205f18e7a6b0f5048dc1ac07df1080e08017b228c1d621cd6]) (by decide+kernel)
def stopd7_27:=stops 40 [0xfa00b836cfa001b640fa001b627e7d0ed800db3e88fc7b24d005da47400eb0054e5da40170eb09d0078e300ee65d84080046d80041627984e800479a40108eb,0xa0014e082270014ac21f40170539f40029c6d4fa14b0014e7d000a7207d000db08612a600036c22540036c1044e0006d82089d00441b611380012a10f20012a1,0x3ba800af3ec00578430959e0af0875800af041139003ae10fb0015e40fb0015e27e7d800a708612a600029c2254025053844e80053846c95003c14e112]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 375 384 [0x90c2048fc2267a05ad06c112c123b6b40238610f717c307c50306cf18182e8e060985ac630303c1ac23358462b535046fd1c2aa9e96f50ad188778e1b8e2f7df,0x49bc24d6109338498c092faa2428125b08495c09298aa124f0224960d8af1110247e4185e0cda38c123f091d96b1044b36844b408124f08182496116e0923804,0x8b20410c10eabe0a11d912437acf274c641f509438b71283093f9478849bc23da8aa0a127b092c126b540c1024ce108127708110931a5889398308c10497c080,0x900ce2d01129f11e18ab727a2129b54aa12970949818e0690624251e10284a1dad0218462b7224118251e142f65a128b220e405098cfa8a3108d624118851c12,0xd608681087a818812bc4081890735165]) (by decide+kernel)
def stopd7_28:=stops 40 [0x1de421f602d043e403bb843ec76c009e9e612e0021f2002bce1f6002bca1f615f80bb3c15e5d800af047c800af047d804415e7c801d72ec00578eb9f601344bb,0xb00f8bb7c40bb00f881f62ae40bb0017a40fa0017240fa00108364ac02e206d8a580206d808410eb7c10bb00f821f600209fb64ac00438413f4cc00ae89f9e60,0x297800879a96800879805010f900a021f6296001044640106c75803c40eb0010e40fb010881d6f87]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 345 1191 [0x8027c213accc8b34228618013e64ea64f28a7f4b26518aa0683600ee4cb4875d31f9a3de72591140c141b1a91eca4992c8684e9f7250cc3e5a4a478823686303,0x9430045c090022e282288f7e388409c83395c8626209b4be22688b52d3113686bde3f58627beb5aca301355045aea7bd46626389080c5ac0027d50a2551989a8,0xa9139119e991a72f92f8811d84541642faa8e88cf4997c8047604e469cc244011d834c458e08047605984a023b088f114b7008eca3c41445b85108419569a647,0x5186c4d185400cb84aa669219e854189a5959ac87ae53a4ca27cfa9a99acc710a4e9eb2a0a7be08a214e688ab4a05450]) (by decide+kernel)
def stopd7_29:=stops 40 [0xc94803c8822520171836c6005c6d805cd8eb007971d60021d71f6017483ac018b9760170236c02e047dce00b8db00b821842c02e04111900b86d4db13b0010eb,0xa082272001040934e4004882089c800413727203402089c00a408227000902089c800411b25600f02089580091087d80a40822740020699e61ae0021e6011046,0x300010e112b0010e10e2660021c2144cc0041133ec03bd97676e00bb00082364a401e0411290010e082272021020894844800411290011]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 324 1205 [0x3231d722c8244c9c8116069d1146068fd9a990c8213234369d9286491fc8a4f403131f27c47239103a81a101170022e0411826360126d00c630a01aa802f68e2,0x6267613374725a420fd31e91333540cf7d4754863f21df2247899184ccc215267a265e97e8098f84cad9186c4b58060708c427181c710808b91ac630349f51c1,0xc4d8c7a84d7c080c4d6de8cbd7eb2b3acdfb8a04426ae5e24909fa26a63c1941c411134f09a584d1c47e5a0f404337299f532d077e189a184cfc97a225898d8d,0x1373028431d136b026f604ddc061efac13730993875540d1ad54113dc42409b78136b21026ce0304027cca4809ab84d3c066b24d5e8713e203826a604d2c2426,0x26fe]) (by decide+kernel)
def stopd7_30:=stops 40 [0x65d802c12ec004b875802a92ed4c401760059c21f60033421f20033421f600a6cbb00efa5d800821675800871b25611b603ae51e087580189087c8008708612b,0xbb1196c5d9e1192ec01309760043c21d7102156022043ac029c843ac2262edd000875800d9087d801cf2ec029b9760078421f200f7cbb00a6a5d80f010f900a6,0x7a41d600ee4bb119345d8c1192ec4677176232efe5d88c93097728464]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 351 1243 [0x627b884aa0eba8013e51c138f0200c9c242cfe56b4f416812808ec21080c4011709068320a38dcceb138b541387062706a9a14c7109f4566a687208233591d14,0x182a99f4a006fc2137b09cbaa36b31c4a9a084e2c2056d100d0270e13770db482a82726408428e20d21081a82f40e88d684235a28fe31b7918cd751206e26a2d,0x9ad20fe38b5a04e8c01e38b58c607358206c673b903b568284e7c2686a04e6c24c24536521324e79293e9086cd0deb442137f21f221b3959ecaa821b76820638,0x2a6b8e28e2075809db851b10c13bf0705a3616e09d98389d3804ebc09dd813a76b18f0fc63358813a32101c4edc276613af5413ab0274ed651]) (by decide+kernel)
def stopd7_31:=stops 40 [0x7d00a40ba2741560291f44a600bb004a25d807812ec076447ca24c5d80f488f90090e5d809520eb012081d600ee641d60241309d60241a3ac60090758090d8eb,0x7d0085a0fa01a381f403402e09d04480d07d00d040fa01a01104e806805b93a014811c4e805204513a015011e402a023e8042a47d00a440fa01481104e8052e8,0x1560371f60067c11f60010f99f603402349d0c01a0127402568049d00d009b27400f68049d001d504]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 416 1264 [0x8a980a0069c21a9c814bf1c5af138e4788403d7a9c878e6b4188017b1a79a101050748007722a8e22eb0335d4103128e2011714624503c71002f6055102b5a03,0x10372dd2424146d199e91f27a4e65b897d11b2e7980ebbd2ddb3733ae4a82a5ad06c0a7a8a6d08b1c48444b0bae38e3cc71c894235a18c009f028e068480819a,0xd77a832c79bfa1fd74c42061a6f5887f4c266b0b9fa118f5b09a88090dc2e605358d477124d089da66e839320d74a7d365028270d08c77053469e27c99169eeb,0x15315c9f55e9006bd2db525829fbb260eb01af0465ba744289401037a118877dc41a6867a28da29d6db9ee01658a2028e3dc0312e647edc3f4174b9c79553901,0x2013e48db644b0cedd2b14acd381b53d4c9db858f3da96e27a23798d1d3023319fa594d53e5619]) (by decide+kernel)
def stopd7_32:=stops 40 [0x3ec0048943ee5048976122d8bb003b25d800911d93ec03c2976f0600244fb09104d8fb003b208fb0012240fb00123d0fb3c0b71f60216e3ec010dc7d80ddd0fb,0x1f600237a1e61be0011f600c7411f603f023e466c0023ec2ad6000499802f3047d85580e07d80841267d80201267d855800933cc00cc823ec39c0023e400489c,0x3e047dbe0440fb1570440fb0017a088274002e41104e8004682289980341047d8008d207d8008705d13301d381f611203a]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 340 963 [0x4319eba0fa8135741b2291e3389149709818524c1e7683a44c0c0821a757c8a47bdb824522c47fa3cec826a6842414877a8981c3d1487163c12dc809042c7eb0,0x55f011775b3ea3bfe6aa9e9bd7e9ceca3fb40529c20fbfa519e9ac4ccc29362024876738914a30a4f8cda4522d098287a566d22108526de9a757c8a4588f481,0xa74f21e7ef6d35f259ed413e3282a7d036027be7714bb0b588f18482e51e8b58870648a5b85ac52cdefc682c52bd894eb45bd45ac42408295646c3a79fad77f7,0x52dcb58efea14bf6b105f796c0b2298e0c435a37ac532dd04fb0348a5983d60d414c30295636082dbd3607914c720da4298604fac1e860f3f04112298b58a5fa,0xc514d01c88a758513c280e14e7183c8a6ba049e5a4512c0a71b07923f4f9f6dc43c1e63c537da7c896e29b614d703ba358a69bdc7719c572d3efaea0db8299e0,0x1e8e22d140520291604]) (by decide+kernel)
def stopd7_33:=stops 40 [0xd60021e11f600694bb0108694fb0008694fb010b81d64da0011e653a0011e603b023e4076047d8f7822ec00220d92b00781104ac2240103ac02e04411b7c08bb,0xf901e811f600404bb0008404fb005ea5d80041966d80189047c800870471330010e08a2660010899f60011329f600cc4bb0008cc4fb4dd005d808468eb180211,0x846cf9007c25d801f52ec0021f53ed600047133000b21f6002dcbb00082dcfb203005d80f408]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 353 1277 [0x9ee14f30a758f739900bb090a07bd14e70a7180c536d50be00ee2124e496752a55096c26839cea75590367017b900a678452bc291614ef028ae0511c28160a5f,0x51829eef46310ef1c365199a4946225a41a146b0826a72206099a107219b4829f6429965ee0a33bdcde4523c28c6033df52b9ce2414872145f3568a7da389062,0x5bb8a0543c87dfd43ba19c02ec0a858deb1dc15072d60a818467401763d16b009f3ba5efa13eaa21f7c4417453fc0a4b5ae9d4a554753c6a4adcce478df451cc,0x750903140ba047614ef00a8bb30914930a3d90605ee020663998c83e89d20a4e396b67329d464428ee18c44b06a2d63bfa0a5fb582ee2a060544cbdc770541cb,0x512ee5509b1035323ba19c14bb200771bd63552ee297637aea84338bd001dc1addc0c36d5c8cb151b47fb8a518525c0191851fc85a7c8a4f80c80938a5ac9cbe,0x38c4086e332e908c77f40db]) (by decide+kernel)
def stopd7_34:=stops 40 [0xff803ec1262edd00047d800d9047d800570fb78001144cf100047d80167047d80b408f9001e25d80041e27d803452ec0137823e401a19760011a19f600f8cbb,0x2ec01de8899f60044cc4cfb002266627d802b32ec01598899f600994c1d6c001329d600994e1e601e1cbb006265d803bb2ec7fc01a3ec7fc0183ed80ff803ec6,0x10e48fb0874c5dba0010e7980087fc79e20010e7980087b47980113346db0002266d801132879803bd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 402 1351 [0x2b97c277593dc5da6a6ed281a25f7dc44e38bacbe12204451b51c3521f1905542aa885ee2552f8ceed3eee5a2a8908814284150bd28c44b8e1bd684277d7535a,0x143600ee598747b805d91b2873de065ca532f6cee33cd485f40af80d3801bf296a5523dd3b94b38bfa361a17595ea45b9cb052013e13df2ee813a227a0ee8f45,0xa580b2cee45a6b3608401761148b483759b41069bd609126217f48742820f742ea4210ec7043dc17bd081022a114119ca0bf7b4c57f59b5ee0802ec97f36516,0x38231083db47e34a27b05fc5eda08a5a6cf6118350a27b0f718c41369ee6cf631849fbd474414f4d0f717f093cfd3bee9470052c0d4112a05fcaed4450678fb8,0x8d481f2684fc9fdd18986e891b90bfe98801bf000d]) (by decide+kernel)
def stopd7_35:=stops 40 [0x62ec05c0833cc0640833cc03c797601e34bb0031268fb0031260fb6000624fb1800624fb00f165d80087ec7d807892ec0043a83ee2043976012f4bb0010e48f9,0x1eb47dac0078e24600f643ad64a3c75800cb386d8048d2ecf0b397600f25a9f600f3c99b678d1cbb0079e44db00a020cfb881065d80241067c80241067d841a,0x7a1013ec017b97691e03d1f603d0539f400f763add003c75803212ec01efc7d807952ec]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 380 1370 [0x45d691467874065d62145b8c608841ee22c0d3a2045d4d4717f059eea68cfc7fc113a929d45f1a8d481fa62a89f87bc711b9a88410727ee93f8e0d44fca143f7,0x79fd438a6a0f0f35101a2693f147334093f0414347048b8591750012624d0eb0c3866a0f0f217cd34037e1027554d69d154d69d1091ae39ad0838e257c7d3585,0x2491f1c1d6247bd4181648f28c009f086320690d6aa40f3ac51260890e164451d5510970b35100943dd1ee098e91447d4d692335d4d75470c93870d20bd7e9a,0x1927c0c948f1046d470e698e70321a0f700f59c14950541a16c70027c47f1c63e6a2e0a42314590ac7cd4812570523b51909422ae0a413afc045]) (by decide+kernel)
def stopd7_36:=stops 40 [0xb946925d80dc79a7dca091dc7d8095a372740253cb9d6e80363ac365b17603f363ec010a976692d8bb4a7005dac0071b246032363ad636c07580f470fbf580bb,0xe02ed2a4017600334a1f600334a6cfb00f3a5da48800cd3ec0066e83e804afc7d8079b2ec04ab47d803ad2ec0085943ac019197728364bb01292ccfb0129e64e,0x3205b9f600954bb0070d1cf30970060fb1812e00fb167c05d80b580fb007425d9a3]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 321 486 [0xf8368cc1483d9815c30ad996335a0367dac4056fc3052dfceb00d9b03ac0d976b1274426c1b26140f5e15bb02b6e418ad990ad7a3c484c212e0d8f0ad381eac5,0x3c7c1e168fd601ceffd10fdf8466b41893712214613870ae5836acc1483df861e456ec2b7e015c709c5860a41eed1c15b709c38369ca3c056cc0ad784e0c084,0xcd620dbb11e8744215d707b8ae983dc41b6e23c4203ac042ac1b66007cf08574c3a909d0daf00ae781f2d51a9900f1f0c5c83e3b581e16447c735af710466b42,0xad1c0f6706e5863cf70578c08371c09460fb9c66b0370dad021660dbf083f183dd0af1a3c115db03ef8577c47a151cf5057e1eeb01f6c0aed97a0271e06fe4ef,0x6ed9dd1b05d0409aea06eb9084d9ac60a5210dc4821ba65fcd828057bdac0373def057ac1ece15e7081f]) (by decide+kernel)
def stopd7_37:=stops 40 [0x1d49764ae00bb780059cf30064a5d801673253ec84401764220059cfb0168c1f63005a3ed600507dac4c5dac001b27980c860db180321b601e7cbb0190eb4fb,0xf603f1a3ec600fc7d80f05827c80f0a3e7c8053df07c0053bf07c3c4c5d80b868eb1802e1d601e84bb002d25d805050fb2898bb0050d24f3c400c1b63310036c,0x8f005d847ba007d8029f2ec006c94f9f600364c84fb001b26567d909802ec84c006c9]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 336 887 [0x1527338afd8579c2b263df5ead2c04820d6bdc57ca3e86c15f70af9b588514b704147fd9e17c57bc50c424056fc0841a94822897f05535a04517bd0460eb28eb,0x4d8afbbd10b714160242f8af99623223589544517baa8a38250f70f6f02ff2810b03a388580c2ac6aa0a208c420d5a442ff3ee242a4e15ff2cae457adef95cd4,0xcfad487b9b5ec32c1c807bb83dcc1ac6124a83042c16d622296ff18207e0828b2518250c7241143dc23154d609145ef4081d62205831cf72eb36810bf1458090,0x46c161b0ae58567c1efe42c2e0559c8431c1f0610b098a26064102186550ac0c87bdaa3052840810b07908571c9541359924883dcdaf61910]) (by decide+kernel)
def stopd7_38:=stops 40 [0xa62eca5531765f298bb0ef4c5d856a62ec4dd3176003bcbb0ff0ad2ec8262ec3fc817631f17644a98bb18f465d9c4c5dba0068eb18e801d600a84bb7400a84fb,0x173e4029f923e401210d3e400a0923e00092923e00120d13ec0121173ec029f9760090869f60050491f40049491f43124cbb18003f4fb18f4a5d8c1d1007d97e,0x2217d97710eccbb8821a5dc47a72ec0102923e40120d13e49c40123e40121]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 502 907 [0x4075517f90589c223c4b18c04a13c3202f82c4e482dea210d314181916230217c582cb1e910219e2830320816235410cb153032272e327960a520f7f0b0f8450,0x7815ea4588c17c58ecb1f9046b4217c58dc1c960c964162f240b74c0244bcc242e10df05f0e4700b1997b95f2410d70721817d9058bc810b15a3c40bf4a31f90,0xde845ec17c593c1cb60c966a242c96164705f043bc8c7e40395c0bb482122302c8601464b220bbc817d02bf92c890f843ac1ca631f9163f2f12bcc85f10e3072,0x81f0e03f51ee225e03e2c8597c47c477e0d411d0c3e1c0913844ac0b2d8595c81100b2983d667b27189749163b0b158428398c5b8907bea21110b1bb588072fb,0x39b54fb879ec8b39bbf0158b13fb8b3d80ff3d9efc59dc7b862ce6166f0b3581667062cc633d9442570942c594dee18e888cfb8bbac438e0a3631c0ea47e0b8c,0x6812084e67b3e8862ade0e77540c59dc2cce05a1c2b3d9423dd080b4184cf66a0862b1e0e73080d0b31abf0167f233d917ba14bdf6a9a8aa47e0187378116731,0xa8245ea82b74880c5a5c93f100aafaa0aa584273e1133018b4985513f0f7139b021cf65be44daa7dc323f168f00765aa0761815efb54c703a91fd4f705a2c2]) (by decide+kernel)
def stopd7_39:=stops 40 [0xdcf94a16eb0f94b77ad1fd5147f273245e9139a697a01eacbb01d950cfa01d9504fa00a081f60141a59f633a0141f601410c9f601ea4bb00a07f4fa00a07dcfa,0x45e9cf8fe3190569ee304dd91ef986323ec3cc6323f991c347b8c6470f774c8b778c8d1ee31e323dd95c2dd914307b8c6450f7c4c8b758c8c1ee316323dd9642,0x7b843075b00f7087587b82087c87bae2ec3dc8176f5e3fb22]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 324 1446 [0x381d48fea14508338c100c55bf0f2194f475bfe3e857e2f4133879f5c69e224efc4293a31cf6a77e8359411c933400cbbd56e908b1c39138647fdc292fb1f3bf,0xb044ef12904c6df4e8bc4af139429ba663b894ebe02789ca755be29a17895e2939e272ac113ba92e211b58c8ffa9e204550410ce31047c53a060ee9e208446c6,0x7c38e6be29a24f0d921344dd2ca6a98b17816595e1b21ca62131eac14b2987c8756b10904c453a2f12bc4650a6e99bb884ebe02788cba90a685e257894e788ca,0x228c484080500685e21085fd0451891466172240820026defa1d0d079f1541a8b0c9f]) (by decide+kernel)
def stopd7_40:=stops 40 [0x48af7b71fd20a49c39d23c14939ded47f2293057b02292bdecc7f4e51fc8a42c4b72297b12dc8a4117a1efd8bb0f7505d87b922e43dc91761ef08bb0f70440fb,0x327df047f7bf1fdef47f3ab1fd216195ef763f9618599a33cb0d524af6016669e67aa39a795e44e1a65b913bdc96e44e08bd2270b3046ea81492bc524915a292,0x2c0b3046bce0b3286bce581666bb00b3086785982086eae0b]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 234 1463 [0x8014701a03120340fbe9a30b1c41189e36f1cd73d409808607533eaa14421026b80dbc706a7b8201704d80a9622f54207fd47073e2967c024c1a04e82f5062f0,0xc5d296086ccff5d01808b5c0c55047f4319ea18cf401e3204003c60b7c042c5bc71207df45c13485c535ec70a2e9145d00206f4360ba1dfda92e9e22e3bfa27a,0x25e386c0b1c28461b00]) (by decide+kernel)
def stopd7_41:=stops 40 [0x3021dc1350c0880e4d66021c7a84586347b8c08b0c7b861972dc312596e1aa1811ea583123d4b0d396e18874b70c54a5bf60b327c2cc913a166489f0b30450d7,0x49a18b748e831ce18a9cb7481ae1ce28e60af147385bbc1472ddf0c7f1473ab2fd4061c7a862438f51a71c5be6181872661e63030e4d83021c6935181810e4d4,0x26ca16eb026cb72971fc26ca5cbf09b0952dc26c4fcb709b13d2dd216295e]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 274 716 [0xee1fc97702ddc9e59044ac2dcc016c60405ad81016ae40b7b802d1d1c10e381686a8189014446c0b50daa70fd253967cf52ba335c40fa2f52cacfd19ff46325c,0xf79e59f417fc2f8d3fcfb51039f02f7d3fcfa0fb8070bcf47ab52c2f3c1d58b83905cd902f12b0b9705c385bed6e0b819017060c5e0ac16ff05bdbdf16fb7a2d,0xb18c0c2700d4760611958ed028e060d85b8c718182e170f006098108c760181e170b06fd0c0b08301d1c170f4705c2c1b0c030235e4294080c2fedae7b45c805,0x623806a3ba820188656084204d72dd0062e2ea82f23c30cc85c6c1a17170b89aa20c2f2]) (by decide+kernel)
def stopd7_42:=stops 40 [0x27942dd612796e58a10af1a70857ba0c10e70c39e5b860970e70c5525b86041024d35980821fa2b63fda0c10f50970c10f509b3057b009b2bc26ce16ef026cb7,0x43023dc39c3023d661a2fc64c2fe61c2dde4c2de6142dd64c2de625297f30bfcbf9950b79808a1eeb26023de6702fe6102fe6742de604996e4a618b70c4a25b9,0xdd381ee1be1811eff83023d43100933dc66]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 311 786 [0x51c48324caea85c7cec106478230da0c837a814b05063f9de8a93d100b95842e4e00c6f16ea3818d6a95418ce562a82e360a7aa38510c0a0805c8c0b8f804aac,0x199e76adc9c332c188bd5152958663bdf017330ecf4330cac05cbceea065d85bcd1c0cb7216ef0463b4196608c36195e0f44a38193ea81881064d823120c9754,0x9522eb61d8bab805d4c0ba781408ba59dc33dcacf44339ced2f45d1dcf0c45e9067192b102e8e40fa02e861066f95c70335c0b9f8173b0ee19a617373b05bec2,0xa05ccc5381a4e77d7a1a461782b42ece048347cef9f14e8b978346d1c1f4506859d88162f1014958683b9e1a06f7c05d8c3b10baf8a73d0cff2b2df96a40cfb4,0x1a5e88a45dac2ede4ec0d2b43d22ed61d]) (by decide+kernel)
def stopd7_43:=stops 40 [0x35c3640b73dc954316e12e18c1ee3025c31eee83023dc302b87be20c08f7b41811ea183c4b70c083c4f70c0b21ee182dcb70c082dcf77c51fc7b4117e2b608bf,0x23dd063dff06347b8cfc18f70d70d1ce3035c39c5a4316ea03143dcb14a16f8831835c6620c6b92b862ded06307b8cb418f758a031eeb0b14b70d90c1ae30364,0x33060ad3cd2ac7f0f30c15a7b3e38fee831a39c63a0c73847862dc]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 295 1497 [0x1f7834c45032ef8913293a0a404ec0a399fa0e40dbd69a41424bb8c98bb1a16558ee09b177350d2ef89bb427b1c32da2e75c7d176f67c1234dd710946c9ea2d4,0x6852b976444bd20bbd9ff413048b1a0bfaa8ae619042d6fbd4c72ee2ec5ddc1324d506d73ccb2bfbb39c5e0ae669f7a9fa40fcc23b40a6a7f97711d24d034048,0x1c04d694645ec4ae529952450df78e21215cab20852df7a1632b4ab4039f36a5791178301d793b177f4752cc8a9a3199f96a6a2b6fba096e41032e4a1d82efef,0x926448d03ab02f179322de4a9408926444ad025b2f7885e3c2a39ceebff2de4c913340d5d1c429366a27681c193be724f9018b0bc58026b00a94245e]) (by decide+kernel)
def stopd7_44:=stops 40 [0xa5e9216d2f5410397afa63f903922f5f447f4ad1fdf3c7f1c91fdf347f0c48344f50c4845cf524a8a5e921922f490c7f1a77cb2edf247f181fa18f7183a218f7,0xc25ebee8fe1c248bd7db1fc386e16e1ce1c25a870e42dc25c384b5781c208f5581c208f50e1041267aac54b2dc78d417a3c648bd7d9245e927d72f5f547f502d,0xfbe3f8afa82ec57c91722be48bb501]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 249 919 [0x7b5039dd50333e839cda64fb5167d19ff4551021d40cdd250a2fbe67c341e7c5506a22fbe18c608624fc4859f04daa7d1067b1793205e3c516db2179ce0acbef,0xcb81da1179702b18cf501b17974ba0dd45504dd4142cd640355154481548ea38803a0c2040d0c67b99f51c17830bbd9ff0e7f0290217be08459acd455103a085,0x1a072a9551020403e89ea4606863035511b05d8ad08d80b]) (by decide+kernel)
def stopd7_45:=stops 40 [0x7f0e30440fd143505e8a1922f42d450cad2422f00f524fd25ebf3922f45a6016f002dcb7497201cefca3fa81d00f5243a01ea7ce0871eafc63fa454d2bdf847f,0x3e31be09d18d0d325c5bd41762dfe0b916f0d32cc93f897a96248bd1d3205f8e982087eaeac08df259045ebf78fea9e08bd7ed1fd407197afd63f871922f52bc,0x1f4822f5fcc7f0c1099387386084c823b540c69]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 176 1509 [0x488fe50fffa12f20ca8e0867ccffbf214a04ec89218704ffbb51c10cfd45503f751c0d1460692b3682d41562b46c10ad208c977fd0aa07ee86a207d048420403,0x4ac65d05be81596e1c1028b887756a5a9751c411886a67c438de5470433f1cc8708ee63c90d3e3e988c]) (by decide+kernel)
def stopd7_46:=stops 40 [0x2be413a94e19320a77ff1ffc0b897aaa63fe8042e27e0b886996effa2e25be82c72f9fec7f551045e9a8c62dc534324b77f91fdfdc7f3bf145bbfa8fe7d270b7,0x98092d4d4556cb78070c92dc327f16e193e0b50c9f05b8648c796aab23f864aab96eaaa1925baab8feaaa3fc028ef0063bc008ee7d63b8649f596e7d63f8a7c8,0x325564b70c955d2d4325574b70c]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 196 1510 [0xa92e030e3622e046e04845bdd8257512b01158840aa2b1208c11751c8f8464b0571cb72df372df425505c230d82112b056036f5055d4cc05cb7d08559c60b8ac,0x8101785bcd8463bd47695d4420d8011b90222571c40aa00819d83bd4769582e080bf5cd8463bcb8081aa4b80c38da77b7d20411f]) (by decide+kernel)
def stopd7_47:=stops 40 [0xf688b4b78111fd411597b01e3f874a82f60347f55f1fc3a7c17a1d30165b87486996e1d320ad209f05c90486996748d4cbe3eda408fc4e91ffc2a997a29f70af,0x8e97788474bb11d845d88e82087c88eae2ec474817623a16259f855f2f4d5410e3f605c7f561045ec0a8fe6ae70b7357285b9ab822f43acd54be8131fff11696,0xe5d857e6fc0c8fe3761625388ef62edd0]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 112 1511 [0x33e1fbc2310298c42408805006144211c62b4810c62b4518aa28e2b420edf491882315413631884aa7ba88c1104248c4f128c46cb7d0823e508c562]) (by decide+kernel)
def stopd7_48:=stops 40 [0x94b582311f2d60847781f1dd207c9ac9ce90d64af81d1de06c7709f0b12d427427cb509f0b12dc47c2c4b509d11f2d4f04516e2827ca1eaac650b70e5d850d7,0x78589661f247a5b87cc1496e47a3f87cda2dc3e446cb709f5692f427d59cbd82709f2d559427cb556b09f287ada09f2f55a47f09f11b2f559c7f56509f2dc47e,0x4198ff0623fc178ff05a3f8a2c1596e28ba011f828a1625b91]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 128 1513 [0xc230508820fa118291826c6314704d8c62a8a38ad0c6215a125625bd28e08baa88cfab8c569582a8ec4118ec40815a420568231580260aa096f08c1a8ac230a8,0xed02a826]) (by decide+kernel)
def stopd7_49:=stops 40 [0x7a88d6cbd56f045ec1d8feada08bd8391fc56a047115d5b0a1af06e3f93b9a2fc613b97e4ee70b7277285b93b822f5d0b996ff85ccb7c42e65bda1732de0d47f,0xefd84f91891195f08208bd502871ea2890e3d49ac716e35e0871ea2865cb708b1408d508b1408f5144965b86a8a047abc5732de0fc7f571385bc1ec82bcd6c11,0x67bb09f3f10992de114fbc51f708628b72317428e73]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 201 1514 [0x7ebe5a82e84f5020117480455154107d04201561c23100fa1e8841040810c7d28c970f50463a2058115a3c100b92e6b8e92feeb8805c37507dc05c10dd41571c,0x10616f82a88017b4735c9fc5c40ba25cb70b7c25c7d4223d175e829fe8219f9602620de24089fc408b]) (by decide+kernel)
def stopd7_50:=stops 40 [0x51d85dc27ec2f885f6143dc85c6a4bfc42b61ae2a134b71b1d85f964ec2de12c516e7e78851ae4f21325704484c823b6904c823f6124117ae8504c9ce2a11cb7,0xa047a8ef8a047a84096147aa42c28c24a9060c51ea44268b7221305bb02212dc611096f9b6176bb613f0aa3f840ec27d211195e44657e57ec8532ed5d46a4af8,0x165028f52c2891ea589acb7bc5851ea28874b71454a5b8c18a046a8c18]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 260 1024 [0xde382fafefa08bd9adf9742157e8bd985c100ab015608ac407c2f5e0f7f3c406c1d06022e85e3897bc7f40d4f6a210074119ea42ee1cbba48887aaa24089fc12,0x7d050ef6f1361b44a08c76223f5c06dea7a2e3b51c17bb009ba818827603e9b488f18e0bdbaa0700c0405d9d1491e36e3b48055a0c2df1203040f21282307f2,0x7d17b747043a887606843a9e36e2f764aea0bb4ad2770768156f05e26c23]) (by decide+kernel)
def stopd7_51:=stops 40 [0xa4b75c2811ba3f23fda1410f5859085b84b8a087a933982be15c7f267785b93389e96e59610228fb24d145ba47428e71454e5ba41570e7481ce28f50811408dd,0x4ba08b70e71408f51af0932dc94c516e28944b79c12e28f5586ba5b9ae84996ee910a3d510ab87ae24428f5442b21ea7ea28b5742821ce2873cb71412e1ce28a,0x1685023d4507896e12e2811ea282dcb7bc2811fa3f208bffc2811ea]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 234 1519 [0x89fc2341184981b495c70aed0063fa4228dbd4486312460864bfa842121d71b7289b0340bb4030607f8e6b93f8b881755106c10cf82fd73dd4704dcba416e3fa,0x90ec42e3bc7c4d82ead0fe3b40fe0bd049e84f54710081903b8e0fbe8240846d277109da1de3826c360cba0d8aa150012636276846d277076a9ddd582053fa40,0x541175ae0]) (by decide+kernel)
def stopd7_52:=stops 40 [0x8fc822f47e45023f4505c823f0574e07a8448ae87a86f8a047a92e822d49745023d46645023d46bc10499ea285d7a1eb0b608bd15481144d4552207e8aa5d0f5,0x9145a84babb96aaee3be61408f91b11408fd742811ea5922811ea2815c3d710a047a9f88a047a8a041e27a8a0590f51416e5a8a0416e7a8a044d27c88a8a047c,0x2b21835c60ac86b8ac816e7a92a8a2dc56457d3d425c5183d4604b8a3d425c505b9eaaf612e28f557]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 290 1523 [0x67aaa21df903df21dc1b79269182815529d0f04a11777c3da8a9edfefa28ac5ea10ee2ebd8e52620de27a12ba82e4bfaf1481778a278a4170026c0f1cab0286c,0xe31893b3207ded7408ba8fbb5206dea8849dd4774285d808185dc44040c9dcda9712b0531f52b1fd025045de91fc769e2563fa1df903cf0a71c678ac774f028c,0x1891b075c77aa13695aa740eddf5ea2fe3b1727f15fc170059c2b01f7c71008184d83bc70a26e9ddd58ad0ac10958fe93ba885d8903f30ee2e90d4f521dc5c6d,0xbf82e8567bd0ee1]) (by decide+kernel)
def stopd7_53:=stops 40 [0x2ae1ce2d228b757f1dd40a287aa81450f721f285b90f8a287be61450f3bc28a1ee36228a1ef8851835c662146b92b8a2dd628147aac5028f75843e5bde5828f7,0x62282b4f7cc36228fb0f31415a7b8c4ed2ff30a38798d88a387bba1468e718e851cee852c09ea11e28b508f7428f508f145b9648a347b8c2c9147b8ab868e718,0x5121173d49ac45cb7189de28f7183a228f5cc282b4f3bc289ecf7bc20628f7cd7851f63]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 206 1070 [0xcb4ac6747225e5645ea2fbe50bdab4319ee8566b8aa7bd0b826c558174392de853cec242a422e2b05d0ed67fde0bdc1cf80fbd437a09fe5c17fd3c420bf8227a,0x427a15acf8bf5856bd886b85fbc3cecba2fdeea65582a8ad7bc17eb22ebb22e85c5fac25d464129fd14e3b8ed2f3e45ae22de3afad7a75cf6f05f9c9e17ce9a9,0xf57abd8bf9902e7b522b01f7821aed264f6a41717f321d]) (by decide+kernel)
def stopd7_54:=stops 40 [0xe73f78c5b921d18f53dd1c5b8408a693e90f6caf14d09d2dcb102923d4b0a0923f4b092923f45a47f0b71fd5fc116e90874af5028d2cf519d5028f51448344f5,0x821c6ea49038edcc1165d8458468235c22c10437520cb95e90664af0d508d047a86ad2047eac18227c908bc63d6f081c63def0fc97e2d318b78c16e5ba4b918,0x1f240e3a7e481c7c829038ed0b50438edf80871f3f020e3e57021c6e8bb821c7c84]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 236 1533 [0x407f404dbae6d54360803a855a9e83a9555041701b73d17451826cb1c10db69281a2a3dc4ada486048e8e010390462010309b10820d362ebd4051f4120a1a7a,0x46be0a3886426a2034f44bd45510c7d939172dd3c5751201562f53d043bc712792e8a304dbb89dede99e9143b94609b00ea0269e9126a24d411845a9e6d09b77,0x15a8e2b421fc232a8564bd451c408bebf1c51c]) (by decide+kernel)
def stopd7_55:=stops 40 [0xa835f1c7aa81fd1c7e902921c7a938921c7a892921c7e8c4e72ff3021c7c821c4d27c88a821c7c85c821c7e12e821c7ac2a438fda44071fa98e08bd0b59038ed,0xfecb73fb1fc206415f202c4a709d9053fc0b12cc277e1670ce08bd865045ed8a808f58631bd2bc6f6184af85f1bd2bc6f6174afcc2564d93e820876a81c7f27a,0x21bc274b70818457c23c32bc20610233e1b47786b1de1a4773fb1dc274]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 212 1141 [0xb8e83d05fec9ebdb7a12333fe08604de885ea0a78602fee13d2cf89138603c20eac10b8382315aa82f50415c715a8e2b4118020601137a0a8a155827a0ac2312,0xe1e88240cfe09022f4f42115a017a421447a017b0c6205515890c623606edf52e21b123706ba762022e03102e22e3b1154b78c60bdb8ba76200bd88f010328e2,0x1084deb82f45d0f]) (by decide+kernel)
def stopd7_56:=stops 40 [0xe2ee59840c3897c596b0a5d965902ec2042f4be0817457840dc2bc274954b709d20b2d427482cb709dfc5b84ef82d4277c16e13a31e5a9658408236c2742dcb7,0x10e75c7fa4fae0952dc254816e9923f84a89f96e3b612a5bc3a8fc121ccaf14b2019e679e1842bd70de95e37a36a578a58de95e37a40af177f05c8bb8699661a,0x4a843073b0095087384a82087a84a82087ba2095087a84a922843dc254abc21ce99612a]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 298 1541 [0x6f5400c781201eb4716bc7882fc4805ec223c401198433c8fa96f543182f5159af5121541371c43ba121da18c40aa47dd88774243b49584792f535c7797a8954,0x45c85ce57490010b08115d12eb27b5102ed22143ba880d8bbca0441246026845ca2adc41885eff421d88aa5bc40edc017b11e08283a411826d002178433c8fa9,0xb7c8288d028ed21d99adb31c10c134b74a421da16f910c51c42e121c1091570943b09a0875171968c36817294bde381890ec0]) (by decide+kernel)
def stopd7_57:=stops 40 [0x5bda15d2dd33477a414e082278c0d84219e4fe10c1d6c09fc21d64fe0821f2b829c11bab8d849f27f5c5d8a59b093e4fe40bb32f0410fd0dbd008227865e10bf,0xc22410443570227fe102ec40c816f7a115e56a17a40fa1150bd2eaf05e97c56a40bb0b9111207b0ab85c903e8444816e17217a5f2678be20610b7bcb89ffc2ba,0x5d0f25bc3bae2ec2257020886aea408223ab890237540fb843f572827d34c10437452]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 262 1180 [0x216102172b3a2a71d002ec4796e902112d7540c10ed08154409658100c179062e0947060ccaa5509022128b4704060bc1860835c420140182e5547e2108a0503,0x89f485c17f92242124f884204117c30ffd0e884307e2dc023b28f10013e43a86dea84b7404761084306e04008590ea158c1d90306e0c52412df088f1084b8c00,0x3b010c050061dbc7d0610c26360d0c1780315bd3e84c5c09e88060262617a]) (by decide+kernel)
def stopd7_58:=stops 40 [0x7cd40410f725f045f85a8412d3b42d7e043a7e0412d3e48ce415a8a1020886844a204110df80821f24660821bab814833d7420467844ae0467aea408dff8b8bb,0xebf920d1d633e483ac2d7e1689c616a59ff0e3f85a259967fc2cd3541043b47541043f4b341043e74041753f2a02087ad40410fd25f045e92f82087e9b18208,0x3cf850f3c5f0bbf82365cacf870f3f990bbf9d911f3f011a36fe422efe2e9075fc904]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 181 1223 [0xc97a30861d8a4267e7684cec2ee07f44cdc182e1b76265ef4611c1c4cac9e7a7bc7121090aea205e8ba0c5c4fa51c42041a7d1e88b8b86a9c611c0654f06a6ba,0x47f18ad12e09060b84621208c0d16f513ea3c04141d248c4202f623d2311c62361188d809ad85ea3bd09a39da33e97a061b04065804664f184f0c2584d0]) (by decide+kernel)
def stopd7_59:=stops 40 [0x2046ede4408dd115905585cc82b8ff6415f221eca75879053e69055de9056de9057da9056ac3c82def229076c82d129cb3e414f784b4bff9d8bb75f0bbf970bb,0xf8448df93e37e409f0d71692dc35d62cb70d7b45b86b88d96e20688b54eb1fe2147f78b125b9fa9c2de20c6fc9f1bf88127e1fc6fc9f1bf87d27c22511033fb2,0x510e4f844900dd33c127893f086fc9f1bfe04]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 210 1522 [0xc71d8cf3d050ba0171dd455102c5607a82f6e2e241181dbc35c419ae2a8ec35d5a5681158840aa2b5515a121dd440a38ad0ed0fe081545624118ea0451890ac,0x178e21718532b718530bd4483d40ed28e2058ac0e7b6e27c8f04141d208c136318815441b421036f04528c136718aa]) (by decide+kernel)
def stopd7_60:=stops 40 [0xaea440df2631fc98c817f482f481fd501103dc98c117f53a16e1bf48bfa80ba1effa9023f466e917e15750b78891fcf147e3c5045f2c6f02bcd8e11766c640bb,0x8207d85ce8207f16682207dac7f42ded52047e984822fe907897f5058411af5058411ee9af5011af5065411ef5011c3dea02287bc2a85bc2a85fd4205bd4205f,0x166c22efb68047e844ac895e3aa40bf2cd205d88ae]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 279 1557 [0x8eca10101300cbc876256a45bd1508eca3d22ec1374a847a40237204d08fca4150a0411f9564b82072e91ba1967a4e504d9b8d4f65d47c2316bcb84b80858b7,0x6505cffa03efba51149747d1b788aca2d20a7e8085908ae8a68b4885eac4145169034666a7b8046646a79fe808580f9cbcf48042c068d4fa3a61c368e4a3d13d,0xd900bb0085a3d0d900bb20c3d40fdfa92e126221f222b682884ab0cfa4466a62609822522f1236844e484c771c368a48877532bba292149adf73e2292326ec45,0x7d13a82ca551213221782aea2270fd05ba07262dd0]) (by decide+kernel)
def stopd7_61:=stops 40 [0x8d2dc2ac2dcb74db1fc2ac9b4b72031fc22466caf0ab5932dc2ac9a4bb4d91fcac4772b10932dcac4116e333c0af1d1045e8738458237439c23411eb08754bf,0x411be17217a08fe7411a5be208d2ded04696f6823411ea11a1e25b84685b96e11268257de08d2fc9b7a16e4d3d0bb2b108d2dc37f815e1be11a5bfe08d047afe,0x2f05e823f0ad41103ec2e44441104d855c2e41104e82242e481dcb82e411bc2220881eeb82e]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 289 1307 [0xa5b84213603fe045ecbfa215600819545ea14b3088805092e27a18c42ef8a55958fe55008180d82eb1887f3da8876a0fb808ce6c5510fe2e8ee083fa01f4a5bc,0xfd410f705c10d8020614d30aa7b8843b9b47bcba1d45188d885f6d505584b8bc0d9ae2ed60531d6fa08c0103214c3009e82e1b8e0a5d9dc4213d2047f13d0550,0x831160e1b18936b723298c438535c478b80c47aa20431168f8c438bd665c4069e29bee70620c1c374e310614e3031f14db27deb2061b18f01d7201a96faf2e0b,0x3ba2aadc100ebbd2dd0605ee0189373]) (by decide+kernel)
def stopd7_62:=stops 40 [0xbe8de2fa40af17d0457844ae206784488a903ac45570236c40c116a20608b71030440f5bcb811bb7a1023b4ad42f41104e82242f481dcb82f411bc22a17a08fa,0x585b97b1223f90589197a6cb909f36736527c25c82cbd88f1fe2347f7838a08f57868a5bac281047a9019c2dc80de16e4064165ec45c22ec5f6115e4da16e5b8,0x18a264bbc512e5da81c52f62547fb4a0bdcd68bbcd909b893c85d90]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 253 1573 [0x85f8262093f444c551080206013d0c5c10b816a20ee93ff9a91f42b43ba08c487690bd4104c15ed1ffa1dc4508c40b80ebbdb710c0bdd1fe85b7a8e0871c108f,0xee8f52467a810ee6c14704d821dd58ec4f5510aa08606081f7d5446d23dd543691ea1f4f44d82b7d54f4487755109b40eba125ca255122fcea908cf40040c75c,0x3c60fa27a1189f2f25a255cfb1c156ad545681081b17a8]) (by decide+kernel)
def stopd7_63:=stops 40 [0x15a5b87987e97e40240b78a71faf3a2bdd45297611e13a5b84798597eea28cbbcdf8bbf11425cc4ff82e6277c1739ae1577ae15f13770bb1690b12dc5a4d7cb7,0x245dc568ef983f4bbcc7fe5d6659b2ef305e9742064f65b88185696f78ffcbecc4f659e61032cd6647d5991fd65cb4cba595205d8c2018ab3dc64549009ee402,0x9c922dc4e4917e24a1a25f89295e97cb3e48bf59d]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 238 1577 [0x162084081c135ef109402ec504a124f51da5b820947fe8744aa21718c9704040c89fc41063e51cbfe2c1a52ca795258c156318ad0e88d71090ac1f7046d6b89b,0x1434f0149d45182138028e100631f0051c2a9ae50c8c76d48f0027c08009f02242f4f421ff826baf7890e8352dea842b105516e9ff8842162f560b9c45eafde8,0x8cf9425e50261bb9f5cd11312098e80683289312e8]) (by decide+kernel)
def stopd7_64:=stops 38 [0x22bb3f22bc917a49684b5139245a89c922f449490689fa24a4845cfd1252457a7e2cf922f5674917240a1a25b93888b96e53248bf333245d8a095d97c49684b7,0x33a3fa5fa82472dd412397f16aa0b71fd5a52fa2cd4176b463ee5f284e12fe2c5417640a48344f52712422e7a902921173d4a64917a66648b9141241a27e8a09,0x3b27196f16fd8bb115505da80bd2f9405c97c6967f25b8ce9af96e]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 206 1580 [0x929118cb19f00d004d8632c49c87ee39f2524631c031860c403ce40276f7152d3f3e090c6071f0051c118317e0d06317e13d12b2086aa247bac686813a050d08,0x8d77a12e00cb818d77be90d3512103fe09031a60d3d06031a613d7a823a4f701af00276a88422043a890c6783f723e434319e18c700c618303112328632c1e7c,0x21903290faa39e8c6fa5d00c6f87d3d20e5d18db240c6d9fff4849018db1e89ff2165541]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++stopd7_7)))++(((stopd7_8++stopd7_9)++(stopd7_10++stopd7_11))++((stopd7_12++stopd7_13)++(stopd7_14++stopd7_15))))++((((stopd7_16++stopd7_17)++(stopd7_18++stopd7_19))++((stopd7_20++stopd7_21)++(stopd7_22++stopd7_23)))++(((stopd7_24++stopd7_25)++(stopd7_26++stopd7_27))++((stopd7_28++stopd7_29)++(stopd7_30++stopd7_31)))))++(((((stopd7_32++stopd7_33)++(stopd7_34++stopd7_35))++((stopd7_36++stopd7_37)++(stopd7_38++stopd7_39)))++(((stopd7_40++stopd7_41)++(stopd7_42++stopd7_43))++((stopd7_44++stopd7_45)++(stopd7_46++stopd7_47))))++((((stopd7_48++stopd7_49)++(stopd7_50++stopd7_51))++((stopd7_52++stopd7_53)++(stopd7_54++stopd7_55)))++(((stopd7_56++stopd7_57)++(stopd7_58++stopd7_59))++((stopd7_60++stopd7_61)++(stopd7_62++(stopd7_63++stopd7_64)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 stopl7_7))) (LA (LA (LA stopl7_8 stopl7_9) (LA stopl7_10 stopl7_11)) (LA (LA stopl7_12 stopl7_13) (LA stopl7_14 stopl7_15)))) (LA (LA (LA (LA stopl7_16 stopl7_17) (LA stopl7_18 stopl7_19)) (LA (LA stopl7_20 stopl7_21) (LA stopl7_22 stopl7_23))) (LA (LA (LA stopl7_24 stopl7_25) (LA stopl7_26 stopl7_27)) (LA (LA stopl7_28 stopl7_29) (LA stopl7_30 stopl7_31))))) (LA (LA (LA (LA (LA stopl7_32 stopl7_33) (LA stopl7_34 stopl7_35)) (LA (LA stopl7_36 stopl7_37) (LA stopl7_38 stopl7_39))) (LA (LA (LA stopl7_40 stopl7_41) (LA stopl7_42 stopl7_43)) (LA (LA stopl7_44 stopl7_45) (LA stopl7_46 stopl7_47)))) (LA (LA (LA (LA stopl7_48 stopl7_49) (LA stopl7_50 stopl7_51)) (LA (LA stopl7_52 stopl7_53) (LA stopl7_54 stopl7_55))) (LA (LA (LA stopl7_56 stopl7_57) (LA stopl7_58 stopl7_59)) (LA (LA stopl7_60 stopl7_61) (LA stopl7_62 (LA stopl7_63 stopl7_64)))))))
def stop_x_7:=toC256 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2598=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 280 280 2598 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2598) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x5eb4085fa4685f80685d45d8ff1723f8519a2ec28cc176c028cbb181465d8519c2ec2fc28cbb0a3285d85085197614608bb9c1465d851842ed20519765828cbb,0x12fe2fc314bf0c5045f8d9982bd80d995e36650af0a11b32bc6cc117a36608bf443665ec5e8fe66a3fb4345fb4305fb0685f8c685fb4045eb4045fce685fa268,0x4f70c52fc314cd4bf0c58c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 692 283 [0xd471d28b5f28c45045511411dd7d2315442d219d531df5f2d17d164ca0b77af3bf8e141a8e831ccd5442d2d7a1284b0a18e60b77af23f8e141a8e8219e6518ac,0x881020cf30b999acf3ce39ad05dae8096febe3a21082315447b926863b1c2d2685fc937d1d8e660ba8e96cd7e7525ba683dfd3f7cb6082c74d796e9347bc836d,0x820b9f74c75f37e413b33e150461d131c2ad1547606f488421053764a3b946aba882e667c093416b18829b12577af9e93510241af39a116a239317c710843bcf,0xe48340c5620cb502c43a8eb915443ee19f3ae41289a7a992696dc5650bb4fa95ae21212a887de539e4a06daaa73d025cf33ae4aee1c12c9da71c2cd38c4b5e3b,0x842437e7b2d88142811e1242649a1871a3efae85169a747bd0d904bee0d4419f33e24da65beafe1c6889488ce81f7f9d1ef481662fe23b64102c6a205f9d413a,0xafa1d18c172e0221124b4032e220eaf7d5452c1efc112197f7c23116910460a292c111c904208c1551020b31c2a10953464b11e882258c7e7a811208c45e4110,0x470e59973735e221524bf43711f94080a72e5046fc451498493eb8df88d4cb89af050df8a375ae2424023b6f9]) (by decide+kernel)
def stopd8_1:=stops 40 [0x1fdc84043f09247e0c5344f8629a2fd806293e30314bf0c5384f8629c2fc2fc3149f0c5285f85086297e18a10bf4818a5f960c52fcadc7f2b70c52fc3153e4bf,0x4603e804a107d0010d8fa007841f40040419f4004023e0008047d4e0020fa008841f0004043e9200107d160020fa002101f5c841a3fb908307f30e420fe19c84,0xc00083e8600107d001070fa0bf0020fa0020a1f41420041f400]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 999 353 [0x329d8b5af112c06a22321ae84464a1d7251d135c1421f20504c25c2310baa895a0a2372203c408a088d48864d4409832e207d0e7918c2d4437e8747f0a2081d7,0x21023f822df775f0f390455109d10a425be6be23a0879c92d3b2fafc7154756be90b1288bccbebe2175c2fa918828165c0a0b08c9608ae2e877ce6bce792ca22,0xff51255295cac4cf491fd77e6b8aa8207a4a5728cc846239f1c97126ff5c1282cefea4b54cf3917970fbf12d912693ce79397f7fd1079c80f7e08216fc37aa04,0xf585cf3ccb677e523f2eb2d88a98a752114324c54c50ba3da83515d40e245024ca244c3174ea2f22116c54edf31718c176af96b5c4ed5f533cc6305db627b938,0x2e7ad499dcd0be910b9a2d442ccc2acf5948fc57e568754cb285efccd02c3650c3996963fcc4eff34084a0b1d12027335acb1c64c2c7f5da26b239e63188b992,0xaf4951463059e973d628efccb53b4775ad6cd0dfe3448a65a2858fc34d2a0586cbe8766d2f7f9891fe608e8c710b4840a4fad4f98e17bfe4d03f12a28c60b3bf,0x89148feda2d4efca20a2d28ff5338d163468d6ad86d1d65268d569428872524b6a7ce79d484c91918cd751d0af90b9acd1dfe799b89132261232f3cf37729be6,0x444efedf2622d48ffd310516977e6daa9a3a6909ab5e4694288728a4b6b04acc405145090176a6693b668f9a2828241539b68a77e6b04b6a599c7e92a1217312,0x8545050c9da7afdccb4753b45fe465e4a77e05358250efd1500a56c28a36947464e41028883698a3bf24349f5e86855482bd36ca47e3a096d4b33efd256e4281,0x5cc2db52d60d1326c46951a5b6991a50a8f7f269e5a36e5dc8aa4b7e51282277e4da69bad0b4757b461e468244523f29ac128247e14474d6149ca4b3bf28e81f,0xa91f941751d4216ca8adda4fef9d497df981a27bf96864048963f30640fdbd9147e77f098116a11502c485aa1a0]) (by decide+kernel)
def stopd8_2:=stops 40 [0x102fc404207f99c8fe67210bf081105fa41060ef101625ba41008fd1091fcb08347f961060ff605841fe30b083fcb08047ea42c20fd1071fc008347d001060fa,0x8ff8420bf100b81fe201103fc68c7f1a3045f89d882fc406996e2c63fa21068fd188841fa202183bc404307fb01010ef182021fe201043f57082fc4041b53fc4,0x402e87e85588047e8d1822f4402347f8c100]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 851 517 [0x282da6d58da7b9032111221995236d2e2c93b7e3a2296c0b1fa4e1c847e80cb41e36a2666e76f96a17f2027d21e444c9903f6fe49c6fc741296d4b33efd26f24,0x1d25258bab7ba61a3de45938bd47950723642b276e8f69a8859391b253ba64b3de38ac2e691c611722ff704133cc2843c8bea3b04104423bf449a9047ecdaf5a,0x242453046d4cb7124434b27a0510593bb8fc2847c92d143272ca4a816ef5e31c23a75c84c313e25d9ee8d743a647ca1794fd57cf99760a2822e1182d594f70e1,0x48225ce215011924b4277506a0b4e8881308cc4d16c8d902d640b790148da9a751fd4b708cd4c8e9024d06dcf3a8fea7b505308f945b48947e83f6433058ee3b,0x675ea1bb2083fe406a088322e63e0629dacedfd6aa42722a5c195ae9026e4f3895487f4b3db87e82dd706442bb92aded8508998f9fb218fa31e90712f623a046,0x7886ecf391f87fca0fdf463d0872166a3eb20752dfd22e465eb886737a69c81a75e201232d07a0262984e1882ddebc044736436ba7d2dc13b17992c8a977242e,0xb77af118cfada86d480a762aa08639b20b1d8247880ff9a1186dc85b905215d221b93ce3eb3ef87f4a0310bd441cd47d640d224c117b7096424fbe57c9753eae,0xe88631e907a897b11d8e79682087728d961bc288796a732658213ba82c7445bf4d10842041b5221a96e1eda0350415dfa0fe905510b27761f5baf962f49f9ca0,0xd77043e2dd713d10260236e078fb76ca49e587e4dd7082a4f6a5b84e5ba7458e8cf669e887786e4f38fccfbe1ff20351de2f43eed8f9e8a76b3b7b7ecd8f9fd3,0x3a344a715e90cddc115310a6be8a3b041396a0d4e0d129cde91dcdd90a0fbfe851e2d0517]) (by decide+kernel)
def stopd8_3:=stops 40 [0x882fc4782f53ec7f1050c1fe304143ff1082fc4d47f1dd105f98f8fe2011a3f4608047e880470fd1008a1fa1422011fb084023f4402e07e84488047e880440fd,0xb082fe3147f5020bd5020bf8c31fc40b596e20917a20917e3423f8c1015a7fe61820fb182081ff78417e1e63041fc9fe3f883868ff1820e1fee8417e2b23f95c,0x13bc8b7e40871fbc820e3f7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 838 560 [0x410f7b351c92d4c867aa9d2661a3b8510ad3c8dec82d3b37a8c6c92fab51ad2086ac871c8227efbd9a9ec9cf3925bd9b7a84fe990697d05bb4f25143b7726e14,0x7e8d013a65a49b7f4438d20ee756ebe9e590e78ad48b3d49d8535f11153b108ce8d139e2fd2082a075f11dca17d08ce4d1114774297a51bf94ec5f56fbe071cd,0x883ee1a13ae2a8e3c8845240b9f2869945baf99d3510e7488a329340d198e554710a9951baf81a3221084736809d12d4c87ea762d1cf6a6538d220b4efbf1083,0xa0823a12228c98d1082a8e3273406a082bbf11149408464f6808209df941a930b30849ee2214c5141974bf9af82ae834125be44f705ef14d5444c28b75fa867c,0x47bd9b6de7375c6065338261aa684443ef35f64e55cf6eba4b9ca14c17bd9359affee4279931bafab7f9e73a7b646a3a1220b6f8845640aea49444c96dd7c76,0xf3da22d88421020f39107127d7ae4aadc939ed086a443f5ea92dea0ba8ed46ad45ba0d02891e53cea059a96e4b28ae63412d9ae503a421e32dfd4551d3d96ce7,0x247e904a1e0901a82c77df2d86fdc8bbf00dc3504d6c7f05c89ad24efb48d45539c77dcb65147f0548ebe29a44e6b526d661d91f774dd8fc15b951df94560991,0x51ef3dbebf83c529f8981a522534437e44fc4a0f09147e84826a084d6877e211ed2451247e2432cefeca7e240ca7bfbe57ee5087bb76cc6a7ee4d591107acc4d,0x9011209a81906488422a80936a2149c7fcbef8486f7f504f4907a655ba422c5ad271ff70d92df7de99409eb2977e223f353d74e43bf485e5fdf4fc488440d220,0x150d82a886314705c05a305c5506a7aadc4ec58296921b1f9b12b5c0f5]) (by decide+kernel)
def stopd8_4:=stops 40 [0x32c7f8c91fc6dcd17e36e60bf6036e5f8c1b72fc6dce16e36e50b75011fe31c7fe508bfe41a65b86bf22df9043077b0e410efe40821fbc9717fc8817fc82c4b7,0xc7045dce0c72ec31c21769031cbb2c18e5df2ec5ff2505ff216b2dc6e7916fc8917bc8917eeb917fcbc17bcae17ef39143df1722ff908d97ab391c3df9642fe,0x63942ec28431cbb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 499 372 [0x51c6fcb17a4fcfae6f88c60a78c42e84210bd08c36919e81405da311462040c0a02e5182020a0135d1b01a81a42029da1081075c348cb7a822e0b7531908cb70,0x6c230440c7120c43b9f0508408067382105fc484012b60f502f3f5116c17812ae10290084e12a6258636ea0b11c92d8a38add0d411d094f004a38412961d09c2,0x181c7ea2b892484afa630442492082ef8402a3e90aa20e3884129e48c40808223722738e946237515455040d88231544129608c40d45515451c37504a71d08c4,0xaa21692bd2096f032c425adaece12ce4f059b4a5abc0258c0ba8ed445b045ca33596c138c4285204117108178c1ac608a41392c5c442442f6a29d229f212a643,0x10a38130604744fa4a304b608aa21690a43384b78770dc47665884bfadece12ce4f059b4a59b804bd81751da88b6084bb825cc]) (by decide+kernel)
def stopd8_5:=stops 40 [0x30214bf085385b842942de33c7f8cd1fc214117a10a08bf9c10a5f842a22f4214217e90214bf2c10a5b8639a2ec31cc176c031cbb1818e5d8639c2ec2fc31cbb,0x3d11fc4a4f44bf8d51292fc4a4113e25208bf9c2524f894842fd209497f1a63fc688fe50608bd283045f941a22f4a0c215e90a0caf085345f842982fd804297e,0x304a4bf129385f894942fc2844a4bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 641 609 [0xec230b533e29d417a99ab14735c322591d8e16d3402fe91048ec73305d474b65cea4b74d05bc32dd488a4163a52dca6a39af6e37e8108128221d224908c4504,0x73ce16905dda3047fa593b4c77c4c5e1b92c2e7dd305e093fb219f12dc608bddc1fc90afdc96a0bea08ee66b188a67d057da4a0bd02cf83eb39d440c3d31c421,0x8364a346de73881f3f22c867e0d9489a16856510408a062c910459322d2cd2cbd704f78b9bf51931d285cf94df044ca3a5be1be3a2108231542c0d25cd541409,0x1b4cb375ce727f73de3a0c7b20d44202fb867e1191d35fc51c1065c98464bb4eb45ce72747bc5fc1447878e6707c9204d483e416205c560705887451d4acea4b,0xf108ce7174ae2141081586ba8e1412e7c70a02ac6381c124790dea212a7a9ecb61c8ce6a21a831c484960cf0dedf1c1148c10552389560a38231c84a41091eca,0x21ae12e23a08d516f88aa3a2b0411d114baa8ac2fa518508c560a264912210814712ba9ec70a2052e704ac281c104cb7ab401f81c6388101f92e81961c1581c3,0x10520fc5754084080fe]) (by decide+kernel)
def stopd8_6:=stops 40 [0x940c1dec02503bc104a07eaea05f90a05f86d84a07f040d02fd2503077d00b12dd202a07e960540fd485a81faaa81a3f9550307f305540fe18aa81fc25268bf,0xfd0540e1fa0a8143f42841503f6102a07e82a1c0fd0890540fd044281fa0a8743f42ac1503f6902a07e42a05fd20540fe13ba05fd00d32dd150347e8c4540fd,0x650287fe2a05f9518fe3bb40bf5031fc150347e8c054]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 767 368 [0xcc2089628e29920bd410dc109af0817486315fbd44013568e1453a80c230a85d1ed4175158c70294c0149ea81c4050c5d3a89496c230b6e73c2314b8a10810d7,0x54710214824b68296d1cd7407014826ed4e9209a96e2d71209b773a48263882303fa8295c146e124825012c600a5b052b8163b86c33a49680fede84106f5026,0x812de6713ea21de281082c5f6c297c089685d01386e71569025ac207100752dc5d3a2c0f1f116e5b1709bf738a2cc7c096733a108b69f6ea38b5c571f5515e1c,0xa7620aa0eb822e9d87e4784604e9adea6b8139ee70c59025dc20b84607f50aa203a31640272c08097320d08933952c297c28d8b8f880fc28edaf510809c700,0xa6702205c0298c4e0ab18cf63e06e8dc8885c5a4207e8413be0404bf841107a089622e22b8fa1041b871080b1d1081013b610d4b701a820a0fd012f608c09d7,0x66e07e20b8539896013d6f4aa3fa4297c2e8d8b03f8f8906e2a88279c7f49cf04374f8e2040278c2c5364562e69ca108770dc104e14dea8ee69c8535aa2bf6a2,0xd1c770a6347027dc73c5eb886cd39427fa0853faa139a7219d2082f51053d8178c4013e6a8bd06de02e14d68e04f78e890a5b0ee053b858a4203a24374f05a3,0xc01516cf8543856053f83d44210c6203c72a863120908c0e2108414f618c0a0300a362aa0eb8210fc3741ae31813fe3724a3027ec2c53645cd394086eb5c042a,0x35f560141613dc17bc2a1c847a411703eb80503aa20260]) (by decide+kernel)
def stopd8_7:=stops 40 [0x2dc54c216e9054cb7ed40bf8df1fd4502f54502fe3747fa02d65b92a05e92a05fc6d8ff986503eef502fe3647f7540bf5051fcae6817fe2817b1ae3fd02860ff,0x18382fc6382fdc1c2dc2fdc16ee0a16e142e0b77008bf9ce0bf7010bf48e0bf2ce0b71611fcabc7f00e0ba153345b8a9982dd80a996e3054cb7153045bce153]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 619 675 [0xa247dbcea629a96e2b3d96c0f524f9028baa884fb6a0a0f6f8882d017159a63b5108431884154b1835044426807e248c5607e0d440d57d9fdfd39c534145697f,0xc44a3209c693f4887ed253903f38c441a08c628f8929c96d203ad9fa44406d40d07f503f2519565b08c0fc3928cd4d710842041e68843f3505d4746a0a7a116e,0xd0b81b6d38f5a129c8803a8aea22a80d3277fd14627fa144739b681fc81331825ba9204a1738de71eb403f107a081102ac03f1294a50f9b5252905540e3e140f,0xcc4d5881023a08208a38815533cf3cc467982283b6c04231471470a2296cf79d4106796c13d96c1470437cb110ef8208cf65104a304482327f11476278c12d92,0x16a28837ca308b523104e69d41a885b38ee4b24d56145130504ad280d82a8823154771c24dcca3114451841aad0144a0a09be45dd440aa228c551dc73d3cf328,0x81635116c178e7512a6076982c43b9f12a090ed87a60ba936c96e1340389a06a08cd13cfef116c8350c61168e945afd44506a106a8e1]) (by decide+kernel)
def stopd8_8:=stops 40 [0xb02d52bcb54117e5aa38bf50b1fe3847f7068b77060b760e0b718e0b77008b79ce0b77010b748e0b7702c25ba84b82ddc15796ea0ee0b700e0b27068bf7060bf,0xf53802a3e802a087d2400a8fa00a871f45802a3e8604e17ef0604bf181285fac1812fc604217e30238bf2c3025fc738fe3031ca5f8c0c7197e30208bf2d53057,0x5080547d2c00a8fa00a811]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 582 713 [0xe4b02823a3b8e4a68632931d28b5fa889341a949a8e5a68a20df28cb4f3cccf3467996c1d3ad143a98342cd3fb91688550aec1d343a983eff3afe45a21542bb0,0xe5b74ea0b041ef50db72596fd3a8a98aa88593881dc20dd7cb0484be8c994274940ee392c0a08e8ee39c9e68b2c1138835100b421589abc230a199a0a5e503b8,0x52e03504d792c112d8281303ea24251c4518840828810427b041116d067d534322d114741d340bfaa6fa45a228ed4b66bf32582a6505d474433e9da1db079335,0xb4624eda3108158a38874a30a91890202bba8a382f2c115e388e781414ec40d09d7a8a382e2f77a8c3611889685d095a08c1a880f08c551024eca310810bc102,0x4ca0b366e2b525128251d8e2a52b5b39a0e6aa21626d141b4c56d98d57cb2863982cdabc5be4a2504a3b1c59253363b41cf3cc74e335adb26798c6092c75f375,0x2388a21141a6d8e140a0887758aa21626d04ee99268c5b49a6e55732d17d18]) (by decide+kernel)
def stopd8_9:=stops 40 [0xaa0438fd541071fa5951a3fcb2a307fb02ca8ff185951fe0151a3e802a307d3000a8fa180151f40151c3e802a1793e82fc02a3e9e00547d005450fa00a84bcfa,0x8bf540881fe2c608bf541a65b86baa2dd5043077b05410ef540821fab9517ea8817ea82103fc424217ea82c4b709d545baa1c68ff5438c1fec150e3fc62a1c7f,0x23a47f542365ea868feb151c3dd5642fd4447f84a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 610 776 [0x86525bc6d96967c82c74a5b2ad0eb51b6dde36cb46fc6938e5a6823a51168c8812887435c7114422835da11885304a08eeb028a3959a09411d2d19102510e86b,0x45c2305ab2818716b4a4b56ff7bcd42c9c5e31f6e83ad68253df79a846d52d0e136fb4b5247638532d11b54b7d84dbed2cf91d8e660b28e96cb9d4451a1e6a46,0x1a5119f143a8b4a8f64d0760d114f78a1d45a583508a9ede3b86f56544c0a06d159a99ad682e73ab3347b8ec230358df7bcd176226ba3d5ad42ebfdf6f3bb110,0x92b16d06f3868d3f438668b53dd7b75e73cd739d0c7e018941771fc717b411ee6b4183443bfdaad8b73e23128a6b8bb19362d42bfa462514e71776256554c38c,0x34e388961c98bda29cdd6d29c111f86c1b3dbb1a53a5e882861b44a4d3104ec43931834509a13dbb1a2489cd4100cf4c62d1506ed69ce4f6e1fa0b76e992dce3,0x8ada0820a98dd6d17be08ef58d9ada7ae67d429861c0a29ea6b1a7a339cf05a77dfd44204a08efdf8e2c6823dcc682d6887484957a98b9a29add4d39cf40d129,0x2041296a3d8462a8351536a2b6a4229ab8e211415b411d29d2158c56ad70445688102824b566a60a745]) (by decide+kernel)
def stopd8_10:=stops 40 [0x7d00645d76545fc788fea1517f1de3faa16b2dc6e5516ea8917aa8917e4363f9e98fee9517e64e3fc768feabc17aa1e3faab85fc758fef15143df12a2fcca47f,0xc7d0c0018fa0018e1e4f00063c800628792c0018f2001b01f4025063e80066c7d003c18fa001811f5380063e8006087d240018fa001871e4580063c800640,0x18d1f4003183e98]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1079 747 [0x92669ec23112c553d81866030bc273948c88e8290ac6a086658cfd392d5d4420615aa3a28e2106638a30309c02027ae09da28e0663827a81846ad24b51541154,0x6547e0d414e88247e18191e0c6b067b1d15c0311d61a088741a819160c675b8c6061f8104a5e44ad1a820667adf8e1386618030edaf86ea08208823112d5861b,0x18be12a689a3f6f3aa94acfa22f2fe8ed4407862d811ec338c018ae10e866f95862799346d20b6c590336c1866b8334c47e0649831bc06258aed174d23484db1,0x1a36d623dc7881a2e0d1306878342c1a0ea81a06033fc02c33ec19ee0cf30677833adac1d0ce716cf62089d8b00c9b018c6051342d29d47e1c710a4e8b00c970,0xec1aee3d81ae60d6f12cb6e81ad60d6706b18357c1ab60d5701aa60d4f06a5a3c351c319ec40d43069f834ec1a6e0d330697834ac1a4e0d2306738cfc347c27e,0xe1906df838f0d1b2be9f86dd836dc219f86d9836bc21b56010da71bf60ba8ea56c368c8367c0a18c0d9b27e0944c881b2e0d9306c78362c1b0e0d8306bfa3c35,0x1d044381c28380dad06ff8151c0dfb67e082206fb837cc1bde0deb06f380de30cf0ddf01bb610375cafeb0dd309f8af06586e790b3f0c372c082bd86e3858e86,0xf8f438ec1c6e0e336b1467e1ba6035dcee1a460dc77ca4e65871780e2b27e06e58389c2bd871185a74387c6c386dec7868f8385d9f87098383c209f87058f60b,0xe6b07339073184feda0e5f54cfc396c2a82c149fa0e3308375c21b3e270d7b06a3b58693ad868d901cae11420433ad3748729907278392d50391c0721805871,0x9be443a6c074ba87910e9301d1e05074585090071b89c0ddb27e1afe0d4b6b0b650f219de99643a1c67e3abda2d8074193f4a659039fc1cf60e770739839bc22,0xd7e13f1d5ed16c03aed9fa5324883add503acc83abd4848875584cfed8731841d4ea89f872d845212967e1c7600ddf20d8306a7b5868f83a8c074f863cb619e6,0x10ed307678141d860eab01d1e039ac1cce0e3f070180de327e01d96d67b0cfb3a21d8e10ec32043a2d6c119f899e4e1b0ed61aa6110d2b05b2c790cf74c931e1,0xcc21dde401d660e93073980e4767e1bd60da700775b59ec340ce877380ee3076383abc80e6f07218381c06f393f034bd5a488833fc80edf0e876d89fa7d81dae,0xa087278420dcb203c2c280d8b7bc357c2069b95b8810d0b37e1e0e03c0c01d6e0e9720e770725b3f0def06d580d3355d2220d072743bfc1df627d9f6077b843b,0x2fd1037cc9fa0d8f7b86b1ac79034ec21879393f1021a1eaaa449f99f878183bcc1dc60ed32f61e464205a743c7c283a6c1cf600f1b078b83c4c0787ad8872da,0xee7076b8104221bee036bc206c997f0d67081a7e5e84e2be1a26a8e46fc757b41e7e2d8079db3f4aa398e27e7b05d4773f1a96c3cdc83ccc4e21e5e0f2b027f,0xcfc43c1c283bdc8274fc0e7f5441ca61540d977b86b5840d4320c2719e1a2ea9e5bf1d5ed07a38b60a7e83d0d51a9e5027f9fa]) (by decide+kernel)
def stopd8_11:=stops 40 [0xf60055411f20096cbb005565d80ac68fa0158c1f4c00563e8600ac7d00ac08fa0158374fa9c02b1f4011563e8056087d00ac19e7d240158fa0162b1f40038cba,0xce0080fb008901f2002203ed200407d8051d2ec0208f53ec06e2ec020dc7d8051b2ec0208f33ec007a97601007a9f600554d1f600554c1f6c000aa9f63000aa9,0x4070fb0bf0080fb0080a1f61420101f6830176790176001203e4002407d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 976 978 [0xa28ed41050986f98527296f582662afcc2d4271631c96af0a139440b0d882bccea22582296ea7b06a3a2bd0a28ed474c42814115fac4233cc6304466210e96c4,0xa3b1c29ec1751d2de7992f5347993ee51d13f34d058e94b641a32c15ff78df9a6aa885a0dc23313d4c9cab405de386db2c4cc7932826c0dccd633d8351d0dc10,0x3bd437a9a14cb5e894166d2966e19aa885b3a8e1bcb45f59d53282cd92cdc336782828af065943672f9120b364b57828e33fdc4fcfb47638522d40afafe67e7d,0x6d2101430b4c050bfabe118aa77e28da4051017da82ea6b2a28a385112c34ea3a60af7f76404b6081d48fc161b296c253015ef57e396f535c95510b136233ba6,0x5e5d631888fc358512a411f515ecf10c7334548433655f4d4897f596728aa0b57f595296557d5173101454948af0a8baca1463c3d484c422a9eecf08c5523f14,0xa208c5782d602207e50dca225eb8e23bf0d6144a9047d4372814440fca80a837a46ab933122d285165d654a594dc3f282a888b6a390dc2a24dd650a31e1c0a21,0x24b0debf90aa533ad3d484408291bac2581b95239306a204128e1b82d602ce07e50dcb60a36eb25870cf3cc42bc2a2a6681a42129822d612c15e58e17696a206,0x409394cc4c20d22d2cd06cd048fb9b752c892ed03ad4cd1366eb42b81c6cdb226d940a280fca7cca0a8b999a106e89a33895ab9a0efae59f1cd81206fe96a426,0x382c489ca789a092006f813b4674017676a20037c828d4009f050d6518510013e18c29ae3880a810ab4440246cd9a8233bb6ebb3651445b2587e5cc282a81f81,0x2c0ff5320d422400f702b68ce95f76a23da0a2140027c143584616a20027d1c29ae]) (by decide+kernel)
def stopd8_12:=stops 40 [0x28c1f6c000a3ec600147d801470f30028a1e6005603ec04a147d8014d8fb007851f6005023e406c2ec004c9760030cbb0080d1f6010183ed800407d8c0080fb,0x47d960060fb605801f630b003ec60c01763be00bb2c0301f65804a3ecb006c7d960078fb003f65d960010e79960008fb9c5801f6580043ed216007d801468fb0,0x4a8c7d808cd8fb007a31f629a00bb127005d801ab2ecb003]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1193 382 [0x117301c45bc0b05ac116b08b38458d51086d9068961a7601300e22be115b08adcfb8627d250586c448c22ae10861aa5b869b813a81c4412c0815857fdf6e37e5,0x233e119b008cb86711936b116c388224e04350c098c719fee189ec951b4231e8e08c58461c230603886f810d3f02620afaffe89c4951b1a81f808bf845ec22ee,0x8f58411e708f1908ef9d103ad64911db023ae0c474ca9ca0473d50df962239642674238e1d423860c388c995392d88df8411bb08db846cc235e11ab08d38468c,0xcf08cd848244a652122f0245612273bfa1c488c243e121b08242e42426120f23d120b09038389019470df96847fc08fd99c11c708fb9d11f37a1c465c23de2d8,0x78408935830e09338498c24be125b092b840929bd124f1ee24660480c811d320119f0811932a722d6210490e24964248e1243091f90848ec246e0e2466132911,0x5c2044a4de8704a3c25161092b8128706249e3d123b02416011db0232e12830b58841643824fe127b0093b8048dc81207023ae19cd65b0fb9049cde9ac18e093,0x99488ef846ac7b42272e8957812ab0254e129f0945b5824b6123f090784864469c7b114912a30e8094f8049dc0bd12c92ce234616b2d87d4825360cd60c704a,0x85024300fd12b309538162596424fe1263096384b0c257e12bb07124f09238422426484238e54e44811af09ef123910dfdb895b812b3084a3c24f6d624be1243,0x955810a0479ca9c890236e117f3df09c4e64b70440973838225c610225bef57fa820b1d1080712db096b84b4c082259ea8897e823c612046ccce20725fb9ef8,0x1114608afa92c10842102358815d912f7097990d978c115f0758350440c1e3d12b7024ce124b09090b92046ec2189e484e27b25b8efb8812ef071084bac01806,0x2486a3b5898f84c6c262e13136b130f0098581a9ecd8260e1303097f84bec0b5d445b3d9b8e216cf519e3b8837a92c184c8436554484d6084208c4208cd620d4,0x2d87d486a98154403ae38926967a8cfd621b2afd449a410aec884164353dac44c9c8ecb3886cd412d87dc86a590991850d911d90758c66b678816af8210d9108,0x4b01140900d6301a0bb7030d81750404c9c267604cddac0e33898984bec213331ef1b72587a8237e01abe2dd05d98185c284cbc20d5b6b044cac200d576b28c1,0xd9a81d00898d84c0c097997f4204e273201ace3d0bbb030f837504104d4c8044d3c070421081753581c4d2c09a399c4c5c25fe1343099faa4b486cfba0f581c1,0xc18137f204dec81377061c4d5c83d82209b984dbc26d6136702136309af804d6c3389abb587b1043641131f0260ef74204e27b201ad6030bbf0311837504a310,0x88427660c35a462137b08135f201357541420921c1084ebd519c4e2c09d595413a709d1aa09cf80e84d6c27368e7b044139709c984e3d519c4e2c09c384109,0x24d3519e80d5f3d04e9c027065ac4d6c277e1082c807427764764433c10274604dfc33ad683ee4b609db84d69]) (by decide+kernel)
def stopd8_13:=stops 40 [0x833cc0021c7c800438fb9c0071f60110e3e40041c7da40038fb001165d800d52ec00d69760231a3ec046307db00118fb180231f6f00463cd6008c79808d80fb,0xec058307d8c0160fb016301f6025583ec01eb07d80b008f9002565d8033f2ec00e347d801c60fb600071f63000e3ec00ec07d809438fb0039b1f600f0e3ec00e,0xb12cc274016600cdcbb4800f1d69000419f69000439f6900023]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 968 1264 [0xc4081c1012d444b20d10869a2008383040b1d64ca1403846220da880432d11bfb704cf16519c83758e9b19e505b2633eb1d36118261a20087c5b0d62041d08a8,0x953a8a05135121bf1cd653dc44510e944569644173ce39ac108c37c128c10fb50022609c4745503108a86311568843ed4009182743a220a1fd422a0163aa385c,0xdd312afcd6d1824b0dea1b0f70a2d2770afea278cd60d42d7e51dc41ac10b99ee4b88242d7e512f735b46092c57823682bfcc10b53dea278cd60d42a2a2bfcf5,0xb100d58b9882d7e53de1372e444d408285805d8400fb835e79aa75116f582151515fe6b370a401870173cc2ebcc459a6da00b1897bb95fb2769d4971348ee17d,0x72d115f1bf0f782a60eacaafc400ee670087c5b417dea14358abf142617de532bf20d74e454d05ed4094400f9835998b93746450d67006ac010d8b68b5fd4286,0xc5fc55f8082c2316659ab3a835fa96819ac4ec48a48905887557e0f5a200498010707b87bd7ea53e4cb9eb287d4c8b426d46d50d285bba922912458d42082d54,0x12d457eb18e57e59a6da7dabda06efc8a4f91cb422344678022609cf7850e097ddd100d58f70d344bdad5a7aef4849d2abfaa086d115f0048c13a3de85050e2c,0x28445f4405471929d4d6918843a6857d4d6cf05ac670090c3bc26bac9af96233800ee0586fd2a10a19a8e338b5ae5212c02130ce00ef840b0d94444ca21185cc,0x15233582a89f9b25f982ca1b48090d523b506f1c5e4ccb978aa01078a7a813608993a89f51c1428445f4110042642ba281c231531003be100c72dd0221308c14,0x1a692b82532082619f2e4f60290204c113495c7586fcc52e82ea6b50645789f0915c1f324a215e6b4a6445b7c27cc911462154d71c4087b8e]) (by decide+kernel)
def stopd8_14:=stops 40 [0x15d087d800827e7d8ed80087d800827a7d800af2ec0057843ec0040f53ec0053843e8006d843e879401767aa3d803d52ec2040176900183ad200387da47800fb,0x6025043ec0046c75803c10eb007821f60020419f60021c21f6001043e4002087dce0010fb008821f2017176017043ec0041b53ec52c0043ec0102ec004207d80,0xc0010fb0010e1f60020bc9f617e0021f6f00043ec004287dac0010fb001301f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 1263 873 [0xf6f0c7358460d457058e8abb8b62ab62f59a8287612f75b95dc913e0a1b84bcde95dc9a887638965b21423055cd1c156f020411ee382ad68e0ab3823106c2eb,0x56bc0ad58315a72059b558488821b3e98fc5788ad18567ccfaa0159b0acb8159354270563c2b1657d4968561c08ac18055fc2af6358af10411d28c1551080eb,0x8cac246715d70ae983d6208e59f4a2b0957881076a410470900820861200e082a5895e902b9e15cb33caa34f915c702b861056fc3a2c8add88fc56dc2962b66,0xd20584c02c1e48582c22c0e10b01857fc22bf6050813900afb857ccce2bde05203162bd6d6208e106df9d9957d6122bce5a7c82bc610aef815db3382b58ba8af,0xb19858bd50371d5058ac20574daea0abf906c416272162312c57a0da00c42c3e0115e4b040828161b01eba82af610c606e1aa0b0d84084102d6b16171b52c52b,0xb2d8b62cae0412d9f4a962ca6b72d8b27aa8592c2e6d7624591c2c860575c0815a75b82b0627163f0b1d858dc95e0cea58a57a451822bc960b15811028d86b40,0x9ec0602b279ade40590c0ad58427d9e0b3b859cc082cdeba65210a1f902186107bd89d5f0dcb0b935d79b7ade4591da7cdd122cd615416afba8599c2cc6165f0,0xb9e428421716bab218b4d81258af1c16970824ba82d26164724242b660c15870aa3ad22d26a82b5ea82d1e168b0b43845a0c2cfe258af45eb2aa27d9e2ae4b05,0xd436857ec1820a61420ac9aa0b6193e2d7e05aec2d6e105acd7ac8b238962d5e19c4f8855058e8b55840af7816a70b5185a7c02886678218e1108570507bf901,0x4625e1dd320b362bfe105720dc565d2d9d032f57ba650ae2d1e16d30b6799e5b931c495e4b15af57117ac8b4f8102213ecf016cb0b63875db9285710f834b040,0xb82c0615df0882d8714915bb02b3652d08a5eae2dce5e8b7185b7d510288e6782196670f871afe0d7526588b1f90afee7d20b362db6109b33cb578b6b85a9c2d,0xafa947482d6667166f1ec58bdac5c6c67d22e2e0304deb04f82e26170f00b8583e2c80dd302170702e0605bfc85bec2dee05bcc2dde05bac90b4b81167b12ea3,0xe167354d60af19028056fcaf108ae28e086780638e9c82c0e1200e2bd177c8840857c710810ba8202e66258ae846b40b9785cac2e4e172302e3e4b3e905c2c08,0x42e761017130b71845b2c206ed85d1916bb0ce0b3b8592c0b1983d602b86427c5782b8478a4af173708d44fb3d257170f0b6f90b6390869903381bae4e9482d6,0x2c962046c5ad205cec021aea8e7c82c161172c80d44f8a4285d4c2e9e05d2c02e8e42e6e17430ae0b8e084d80377ce84a3119d62bde03104b025e122b8e173f2,0x82176b00bb394705d8c2b84606f5811ec05d7c2eb6102362d6902b8b91aa06f3810e88160f20466b2082eae402c46258af10dd4141ac112c585c1bc68e1b3d8,0xc785794639d22d7e116e22f59437e2173f0b93aa06f7810e88161320465f285e2c2b882f0e44b15e0bc1805dfca23112c5dec6c177700bb990ce85dbc0d4115e,0x27d0b]) (by decide+kernel)
def stopd8_15:=stops 40 [0xb9cb001f600cecbb9c0020cfb9c0021cfb0088d1f6300223ec04a447d8044d8fb007911f602415602417616a00ab1191ec008c976002183ac004307db00010eb,0x8fb000881f60023411f6001743ec2ac0023ec0020933ec00489760024411f60016e3ec068047d00a408fa401005d808f72ec4ec01760034cb30d70059ce0050f,0xf023ec0020833ec0043823ec0422ec042047d8005c0fb089000]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 1162 1383 [0x2b9ef4a285e7d525a7d2b8c678f22d86040091aa2045a0c2cfe10077d5050bcd90bcb99c45cad5258955a2263284584914f5c84d53e44a179327d2102b960ca2,0x5d45760a4d7882f86117bf0c608c1ca03f17bb0bdb85ecdac4103f17af0bd585e9d50dc42f46d62118285cbc2556a13191309229eb909aa7c791169b082bce10,0xa4389ac45f9c0a602452c16af27c5f8c09b17df0717db082fae13e2fa651c48171c17cf3382f965ad81914b02d70ce00ef840b0da17c70685e8c0a08c1690ceb,0x801df00af7882f7e08cf0e6dde305f9d505ebc83705afc490f1c16cb4705f3d505eac1e2c8b5a05fbd1c17eb0718c16c709848aa4c705f2d505e9c0bd1816bf1,0x69f486e27a649783e0488a3108d71c4087b8e0bfd9233582a99f9ba94da02fae051eecf05f0c119e148a36900bfb811005ae0c9782c362fe603846546d417d30,0x20b1d168f003be45268dbbcd3df492f016d3025f2082689efe4f602089782d9e1d61bf34cba21d18c48037c3cf350600c318810f71c17ff24620d8f44eb05d4d,0xa306e183302cd813392932305eefc371182b00c138e305bac2dae2736da0d38a50c118607c00b1850c0d810605c30260603c301618077bacdc104742304d6118,0xd6d6a449e89499182f1bc78c3384618c0b37e8cb182f1b830be430b618c1608c2b8614c309e009f23bf16ef0ee9648c2580303002c6960c238610c307e183b7,0xa93702670311605bdd39a25726e0c4399d1b16204370ebe6a01338118830c3f96b52257a802671b8a187b0205bcc69b3da704bc73d84f7728187708c39861bc3,0xd81e191dc18bf7b8c5d862dc7aabf360b062cccfad0c578961b9b062ac0314e48628c313e1aa016db088a649b8840c4d8625cce312648f458c47b5a912278a7b,0x30fed630de00930c078180b1b0636cce0c6b90c698961b86c10c6790c6585b38c6386792f049ad14aa437258eff5d231864afa10316e0d630d6018077a15f8b7,0x58641c2320618630cb431fe37063ec031ee10b7f8142031e667a8b58ee1b92cf7063bc31be01f51bd60c75aa33cdf94a65e090024dd6c831ce18e32be31be3d4,0x191b54100774c69bd2944ad12be4bbf31f99a7ac9ee64075c22cd640c8b908c7795f18bb0c41861cc0c1b818330c0b89c604d6e2d4e16a30c89bd059b190f0c8,0x54f71206326e3d0639c3186f718430c1f893419331b064bc2c64ac324e2586e01078168d9b8c91849792c170312db517572010981917218e32f7060edefa323e,0x864fcce312615497888bd4a1dd9424cb3dbc885ed502e0e0077496a4f2010791b160c9d80496bdc8ba99064dc8166b008c5f818770308e181b7a129a6ecbbd3d,0xbe067170b046086f500b6c3b8328e67166f1ec63ac232b619570ca98f4137ac194f0ca599e20651c858fc156aa2d57c4ba512fd6710077c2cd615416afba0ca1,0xb6552954e4960ee4f4f3db4890b398191b0afeb506461ec31263d55a4618c00fb8613c03519f21a1b8f5128157d26738c10196f12c9786b065ac32ce0658c032,0x232e625e0ba885c3c2dbe8ed37252694]) (by decide+kernel)
def stopd8_16:=stops 40 [0xc0010e7d800873879800872879801132ec01329763fe00bb0008d1f6300023ec002387dbc0008fb0008a1f60010979f61420011f6b00023ec04a047d8004d8fb,0x3c1ea7d9e3802ec01e8fd3ec00419a3ec0041983ed8000833ec6000833ede000833cd6000833ce3ec01771f200bb003125d80087347d80087307db00010e7d8,0x1e287d803c25e75ac0078eb5800f1f728f1760032cbb003e25d803c7927d803d1fe7d8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 980 1629 [0xa84deb0175109f4ba726e169c838781b4c08016f6b72d3d0426e00f9a636384ec95329fcba936a4838581b3c0624a34d0064c9d35fb4021b4d6ad62a599e617d,0x7675bb496d9325001bed6d0ace1b0a80a4b0df30bea4621dca3112ca6f30bec71141a821b92c01c4c8a7b9c70b50ace0ba800ee8e5ab23ba19c02ec7b64d2e67,0x8ceafba7a4e6c9f22007b8dcd36159c2a084d04370d820853058567a82225ca6dc923ba19d9e7b3d42c25a137ac0ace6db5001dcf2cc63372480126071708201,0x1b6c0699a7a819fee0089b1351b112f6b068041e04161b286e204154979e6e59071f036b8499a7a5b888083c2bfef1bfc4d449a79b519ef44c69373492f071b0,0x8cc6132a4c1a5ccdba01eecc4ae8848037c0a5ace802ec3aea006f84a33a28ba201be482e2402ec5f736e806faab3cd1b40b3919cb61adda8aa4bcf372c83918,0x296c08b42311eb222dd292dcb3455009ec1ef05e988d9a063cb38202c40ba5a825f601ee044c42356818d2ce080b1021476a097d806f8cd1508818b40c2911a8,0x671a2a89fd4104f621d02fb8140a3638664a75e4f4db45533fa88f71c2afe0513d828b65a85102427508b4670024d986c1663cba520659a36c75544fc3dcf62,0xd1138395b5d440b101ba693f102a3851545ee6a207271ac40b04b774d37e2670b53d8eeb116a7b04775891413deb02827bd66799c63e699b3acb60d4d4c13b12,0x5358afc4a4b60839b8630a0815f94af358becd410733080e5349f80820d41a881a9ad545fa6a08397847b49acfc041050a04510d4d68168231156751097b9111,0x1a303230c4e2b20e8e1d8e14163a01278606543134cc862b20e8608c99a4631039f84144d65403ee1470a20037c8a91ac2329998e2073b01c49a502801f70817,0x211c6437335c833862d22074f0864c4835801be039500fb84519af304cb7511ec42be293aea215c64ea21473159d6515ce09181950c4d0d38ac83a58b4]) (by decide+kernel)
def stopd8_17:=stops 40 [0x859760251e69f60254819f60256e3ecf2c01760254809f6300363ac01c6c7dbc00d8fb5801b1d6db017630e00bb01e8bb0078d1d63001e3ac01e387dbc0078fb,0xdd005d803cf2ec008d976b00183ec62c007dac0070f30190bb0068e5d84b802ec014c07dac0180fb17f005d800cd2ec04a387dbc0128fb0128a1f6b004a3ec00,0xc400bb002ce5d80b45d9b4802ec0482976009bcbb1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 896 924 [0x224e2b9126b1adb1ac9796c59cc0a5b909318448c572246b0c338d5b89782c74230497c223e08c284ee448d6b806b4c3382c0e359e58fc88e311ec06b2d1c2eb,0xe9197f00a6184edc2646127315c791af30eb06bbc2ba197f0d7599c6b9c0a4062c6b8c90cc38660c85fbc84452fdac49bc1c45258d6f9c7972255e0a5d84499c,0x8e4c80d8b806c4c2100e361e58f4893aaa21af3541b0b6812918360e0288f71c1b0306b1aff0d7d86bdc58e6b571af70b9d814c70893b8ae3c8d778c3a411d30,0x46b1b27241f814726446993ac628c0d9183995c8d8f81753586e52d82e4cd44201b1b0217af237359acb62cee14cb09dd84c9c24fe2b932035fe0173f0093d82,0x726406d2c02071b472cba4d3e638357647b01b43470bac6cfc2e860534c2250e2b9123b1c1b3b00d938421c9940366e1358d999659269b2236b901b2f021b2b2,0xd4c2e9e115430a6bb5894b8388a4b1b533932e549b8462128f0853841472a406cdc2358081c6d3cb30935198e0d95aa21470bac4367e15d0e82128b085181614,0xc6dccb299043aa3836c64806dbca3835ee06dac0511ee3836ce0d608e98e48ba59214db2129b08958ae4ca01b63008cbc4205d2c36be671b5b247a2c6d5c8405,0xec105a106e4c0836861b8f033261b8b0dc3b95936e837061b6b0d51806d0c216b1b7f08dbd8664c3382ccfa40585c22d8175bb1c129f089782839520dbb84201,0x157cb71b7b143de020a06bfc86b0c0dc1850ccd9257c4058eb1102ba50ce21b9f06c77d837361b972104a3835f614357e4350610665c216704f1c6b2815d2e9,0x63a6c10cd18553db992518844dc226611ec17366a0cd5aa23d95d2033460442113312cb60dcd823044f46dfc509d7f10876a7b40374e8e0dcb8102d4706e8c6b,0xd5c84089dbdc6edc376647bdfe5cb906ebc0dd59036e61b476bf71ac70d1b8671c3386c11089d843396162314f65b0410cdb84118ed4d60cdb867019bb0afacb,0xf2c3388da597b43476433a6173520338ef706f1dc9c9ec4a8c089f816904e217de8129056cb95221bc3036ee1aaf1ed00ddf86eecce369611ac42050339e6705,0x1bd30de7845023a0a06]) (by decide+kernel)
def stopd8_18:=stops 40 [0x1b25d80fc5dad3802ec048397600784bb2b9005d804fd2ec0782e40782ec00c7972f001a3ec63c007d80b85d803492ec39c017600a183ec600287dbc0050f3,0x16b2cc6e40167107b0110bb0048b90048bb003165c8c0015a7d8c137007da61ec6262ec0262ec3fc6176300103eef002ec6002253ec01c347d8c0070fb7400bb,0x1d8bb0021e5d80505d80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 1036 1776 [0xec37a6a827aa9a012302054706f7c2351d4086f6c006fa3923c99c4803db86f3c23de205825bb269bf12155041bd70fb68801dc202c758887cd2867114363bec,0x7665e447fa4d79ac86ffcb2e9ec671100bb3a080df38674f9a908cca1be37b88bb540deb93357b44207cdd754cf1608cc8ce23164b63b9b4eb18c91a4cde401e,0xe447bf8e41f0c204145e4550492cb64bc10f631c1bef08a31667213fb8843b53dc7100df5840b51c1bf31ac100e6921ef1bef0df59218c4a7b5d3d359d231201,0x8a9e9117939949ecb608244e44118ed4d608113919c97a253acb606dd048bc8aa7b07cb0462a82447b041f1d5109ec9780e01806ffc37f61bf75444bc11590a7,0x54aa3e1907d70cfec14a628dab1a0a358e118707c9e34706c08f2d043e44a764a7a4705c38261c0f23d807b81f4c0e0590e03915f9d6ad6eb7ad30b4d8221233,0x803ed870dc23de205825b8e03937e21c3b0e1b8f687401dc2bfa15b5db4c0d11c330e17878d5e1a921d22cac89ee459110900bb0e158709c539208998cfb01c7,0xa8e803be1b998926dcb60e5d20fc64388e038089a593f2401df08388608cb7a921c997c803ef870ec0818e05900898041104608351d40870fc007ba392249984,0xae41fcc5b9cdbed6de5fd988e6419a6e6ef9cb241fbc3b1c1c5b0049e1c571ac713c83b712a429cb641fac27c1c530e27a3881f9ca0c93d208389610df88f60b,0xcb71c7765321ef1c3f0df986f6d09f769e9286cb3f2dacbf93114c7f380cd4caa4f826a03fb806fc38e61c6f0e358719c01278718c38be1c530388e6da46409c,0xc1d332391e52c722c8b6390e0051d2f495c19f5dff26bc6a0e318715d1c8fa4ca2440ff61bcf0e1b8741c830096e38fe4df882d3437d605a1c5f1ac1c7b54157,0xaf0e5581ca70e5181c9f0028e4335a379a22bb672da4bf53104c4331e494bcd3125db25fd20b26943eecfbd284138100e080300a394bd5c40e4d858e8e4b8724,0x7a63a91cc30e5fafc90591ca57f726a04078072d2db6da0b1d42e5b297e661f98ee6969bb26999164922b8210161198dbadbf6407259197ab8e5d872dc39661c,0x8cd2525d53edf720b22919796c734c252c733c7b3350206c102e019712f495c2959041ed484098f60a42094bd2571d61bfedcba90e6590e63a5e854a6c65f898,0x908230621d4265ae97da61c98de69390c864207c0def9d394d1b4d97880ef8739cce042648738c21639be74a4e4736c0e6baa2a12a8c8cf4b5f2d84c3b31c494,0x4f8815dd35161a03be0402d70ae08855058ed1f281cf3053494f21e7221ad967947485f520b2091572d8e77908152c73acbd8]) (by decide+kernel)
def stopd8_19:=stops 40 [0x9c1ee5d87b842ed207b976c8d17ec8c17ec1917e31917ec8e16ef1916ec8a16eb1916e7ca3fc858fe4e668bf273305fb02732fc613997e69a3fc848fe00594bb,0xbf2271fc89c2ccbf1493057b01492bc524e16ef0524b7149045f8a4842bd20a495f21a3f9a78fe4523f9148a497e1ee68bb0f7305db00f72ec607b9761ee08bb,0xb334f2fc2ccd34]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 787 521 [0xbcf19ce705c991cfb08cf8aedee448ba10b05e8384788e7a896335ede5fd72645e0ef2d5467b7f3a782478bc73dc31c1109008e82a26425de118f08c3803d1c5,0xcfb2b1d07026c40e85a5c741c6bc1de5828167f79f5c177af18e0d4424b1818ba745b932204100c39c6758c171045f1e210e8183d05ea0ba8ac1788e7faa225f,0xb95ae212a88484adc10e9dbd1d3700683b5fa823a3a660b8303a5ef474ac23a4e0d032ba88d881d23063a3e00cff6be3a1610e8d8742d9c0e8b831d130e87810,0xef8843aaef6a2101751d41c7fbf1c1d5308cf81c10343def8ea7aa225fa0aa212120c1007e8e9b874ac3a3e1d130ea58058ea39d23c750c28f781c74fc06859a,0x420508eb182588a1d5f0ce3ab6102c762bd0467b06a3a087a3a761d2f19f0d1701ad702739c0cb71d05b892204034018e918745c2fe1a26045509ce73d2dc745,0xb05d445b0df1d7b0ebbaa4b1d670acfbcb2196c105d437cb63ab6147bc6dd5442c1219c758d51a8996875cde88ead875bc0bb3708cf60d47418e0eb58759caa2,0xecb842121bf3d96c0768c85021d9f0ecd81d9708764daf2d2f63b1e0762c2f23c1d870460888443b9f18c11045533ecf0c76383b061d6b08bfabfe8ec7075fc7,0x7064767c3b76a8287476dc3b661c891d9b21dab0cdc8c620769c8402f1d45183b0e0113f04963b2e13c76bc7a8a305541dab0ed386a3a9faa8810118e38b208,0x29cc94a38285f1e0e7b825cb80ad7a82f510b4afd726445f2d546739edebd8ee584771c478bc770c39ee1010442e67e9d41382f1dbf7a08b882c5f1e039eed71,0xee990df83b9ea9ae38b21be39923ae37e]) (by decide+kernel)
def stopd8_20:=stops 40 [0x1ee30618b71df0c5b8599a27c2ccd17ec02cc9f181665f859942dd605996e166089f0b3045fce0b327c2cc217e902ccbf2c31fcb0c2ccbf0b35492fd51c2ccbf,0x63f84d842fc204317e903183bd206387ba47818f71471fc30e347b861c60f7601871ee3030e3dc3021c7a845862dc354316e5831a3dcb06307bb02c18f718583,0xc0821fab8317e18817e18209f9ee18209e9ee13]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 853 1907 [0x103bd601de70ef1adf420ef190091840777c2043bb642024633f01dd754f5003c618c1dd702d7437e8747f4029646b8a3803c633f1d97003dc21199fd410b53d,0xc6b7c07f1791f9f899fd4140221a60212e02080f18753b1e070f019028467f52a35077fc877ed525a15ea08efb8cfc440a1df300ef7b5d470078c00a58765c23,0x810810d7001e303c1e1e070a4036e4208805c411d014b5401e308029640f058780c2875085091be202eedd10f07a5c1e0b2bb7c5e0efd877471892272fda803,0x23a03c60786caa5508567e318904f535c74014b0c62a8e99f8f0b8784c3bfe01e30b804d967f510107088024601e320a24085e8810078d1c439f8285bf003dc9,0x823b10fa0aa09ed0f158408ac406b190f138100d0847b1024ac0357d52dd20788c1ab656210f0f80355cac400f1823004ec0880898776c03c640fe02b5c044c2,0xd8b00b3adc78ec81010f78f2990f278035dca58f25bd1e4700c38790c3c5e771e3f7a3c76078dc06b98df041e3300f1780d6f1bf5035ad5047620341181acea,0x65c03c7e06a1396e02760c7459f030364cbd04e709d7f2dc0e8c21e670bf8bd0104f623cc6a8ac406c7804ec3cbe1082c74f418e67c03f443cb643c9e158f2b8,0x100858a307a3dec7036ac3cee0a4e383d1601e874707a0c03cfe18c0da700f3982d3046d0f3d841e770b11e733b00d9b0883cde0c1de70f35814fc6a7a3ca603,0x3d0ef983a71ea30f4fa5887a5dcee8f4d9d806dd80f0c2118850af0045c01b6e01e970f49804413fa82ce704ea7e2a88b601b661de75440216056e8036bc3cf6,0xe8e1d683be61021a00dcb470f34b710e9ec408b71c1ec75ba00dc70460f4b9081ec321daa81b8608c360f4990287afd515eed03d761eb70f5987abc3d561ea73,0x374c03bf610ef8e1c688f50f6784f1ecb21dd4b133f551d880373c03be]) (by decide+kernel)
def stopd8_21:=stops 40 [0x62fc302e07f860440ff0c0ba1ee1810499ee08d34bf983fcc045f89d862fe706287bce5818f724f1fc3043077b00c10ef0c10e1eef03043dc304287bac0c10f7,0xee31e063dc35c2dc39c316e18a183dc606287be20c5bda0c5bac0c60f718b031ee1b216e12e18b70c08d1fe303023fc302387bbc0c08f70c08a1eeb03023de10,0x31c347b8c0c70f77418b7fc18b77818d1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 874 1961 [0x6a06f981ee30b9b1ca8d08c2868037bc518507b7c03db640f6b8106f5958460f698140885768230379c215c230a03d8643b51c1ebf01bc605515d02241b2868,0x1efb3bf7c4058e8aa0705863116ea381c0e1eef02d6c707bdd1c1ef31c6070187bac0b9a08da07bbc3dd6401bf60508cfea546381bee8e54684616383dcef4aa,0xf2703e460163e3e00d0c0ef2c40f8d99fde71f1721eff0b747c4ced00b180e1301a1841f0f0f8590f6583cd7796339cf0586e00b180383c080f8387c0c0f7f84,0xe2308068e1f4b2e777c0093087bfde83e8e1f430ec07b3c1c3e11dccf83e7e178074610f7dbd43e761f375437775111fa92e5c053e6a7d41f337a3e5e1f2b541,0x11d04038bc21df1ca4d0408fabbd471a1c56d77fece045ef47d2d9f1f0727dbbb121f5308eb4389dae00eea6d01d77bce3e7eb71f03278622f422b10fa7829c0,0x233f0d8f93bd8e5381c8677c56d1fc100bbca38287c8c3e1e1f730ec7dbc3ed61f6703ec605d4a700e3f2b11636dfa8ef1dc1081f5f0fad8404103e3e763e160,0x8162f44e6db2d58727b5c001dc8097d5079fde3e5ed729c0e4b067e73c038704eb9f3f10f95bd07dec3e861d82c7ddd529c7cdc01c8e17d4e781e0ee138d388,0xc3fb918c5adbef43f261f8f023ec61d84e83fc937f635d3d82d9e3ebe1f8b0fc3a9ddba3f060c7dfc3ebe117fc956e869a1ca6d797b38125829f3e3e66d77684,0xf730aa0fb5b3e3f4e141fccfbd4d01db081fa3063f3e43ed61d1f6f14fe67d85b381f935383f063fa9a9a9a23da10fcd81f972fe3f1e0096c00b384290fbf90a,0xf6981fbb67c75207b4c3e6efda558844e7ef2219cd0d07ebc0fd19087edc0fd980b9c08ea13f04422006fbf8902734b40cec3f563de243f3e1faf0fd58551d1,0xc7b6c3e863f29f6170601fc354fce57bc732b73e3a7b18c43f7e0096c00b3810412561fa488553337de87f0c3f7e047ddc3b1ed7045a4e83f5937f3b44f60b10,0x1fdb03f9618c1047519f82211003ddf8481398da06961fd70e890fe387f6c3fae1d17f01f7b087b7c7a64e3db611fd30fe7907e33ef234071c207f2de8fe390b,0x3ef9a989a0626]) (by decide+kernel)
def stopd8_22:=stops 40 [0xf903982fd810397e3081cbf207045ec8a8ff2263ff60c5fc888fea0317e58a3f86245e86245f8d38fe3030569ee304dc31ef986063eef062fc3cc6063fa43c7f,0xf5a9045fc8e822fc148d97e20b20af0b51052bc5b4d17e2da60bf602da5f8c16d2fc10b697a085b4bf9c2da5fa216d2f420b697e905b4bf9191fe45c7f207345,0x12423fc8f8feb5608b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 663 2039 [0x1e3e8e22a67de84fca2b0c6d10f0f025b8e0820a99d702172059cf51d8e07858b510085815ba2dc11456078784032b16c31346a1512df8aa23d96ca089ef1b7,0x49430147039f8919a9facedcff568868009b01e4e0041d9f803662d9505f494961a7e23d926552261e46010aa9025b126ba63a5461b89804b60059c2148a856,0xd80f2f07e68b3f412d2240293f414b200a384f63850b9f10e6028e0418676e7cead420026c07958f6d33f09391202713f0a29672ae40c190051ded4163a27e06,0x61a7da8143a85a0446c6bfe203ced9f84bcf3a7780acfc429a44a0624c73d0197201e3061a7da865b70b45f9d67e840a39c048c89f3f0298720fa024613f4004,0x42a8923104621480a202fa0ba8ac0e8a28e143a82025ba802f62dc714705de588877c104608877c422118351208c76200f43010331c29e428810d00226288424,0xe085804daa2b03a292c13dc6d889c1621db7a0396c631211420e2e0d4e7bba037028d02290204104420dc10221dfa8aa1b8e20dea268caa040856518851c4e88,0x4710e8aa204484426f420aa040a0371065c11c620410354013e04318a231046089084a2e2f]) (by decide+kernel)
def stopd8_23:=stops 40 [0x607096e1c208bd0e1085eaa58ff2523f8f19a2fc78cc17ec078cbf183c65fad68ff24e3f8f1822f478c217a20aa0bf105245e882922fc41462cbd9251fe48c7f,0x3fc978ff25a3f975bc2dcbac117f2563f8af9a2ec57cc176c057cbb182be5d8af822ee70af9762be10bb482be5d8709a2fc384c17ec0384bf181c25fbc0e12dd,0x1b5822fd21b597f262]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 495 2062 [0x8444b114416f15880838f647d54706dc10886756231c11090462044b78ef88842310d440811d11a627aa67a0a399a24c4f54c1a84e2031d13d1c628e150e81b0,0xd2281a605a82154636228204982534c4153e3605458e082212e15df11047b04101bca0a5828d767f477c4406a21084aa204428e06a3899e85515c70be82a88f6,0x88877c10467b1d0440aa0890464fe0d474230423047418e204420d0219c2304744205108a1e80b1d23d470a28e1440886700c0e2020e058e802f623c2aaa212d,0x48c14118aa20a085620a074140022614c4212a73d96d58ab8e256029965d04614104755c7044231471470a08e96cf79d41012d8223d96e38814aa5386f0de5]) (by decide+kernel)
def stopd8_24:=stops 40 [0x1ee096b4bf3e71fcf9c117f26e3fc9a8fe10300bf4900c1de91e403de4cc7f1d00d1ee3a0183dd80e807b8c1d00f7043a01ea11700b70d5805baa68fe6d6b0b7,0x22f450c217e28619e5ea41432f520a197f27e3fa8805fc9e8fe4a017a4a017f2763fde805fc9c8ff72016e1cf00b7c900b7097805bbc0500f7580a01ee0824e0,0x28608bf9c2865f8a1a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 530 2085 [0xf2b040231c550338cf74242a885025f45fc154431e7b0093143a88455058253808ac961fba3d91e20552dfdea3894b974ef94e577111be2102980246028810ab,0x8ce20deac46a244d5829008aa4b889bc15fbe220e88d49622d884212001cf0842102aa5b8215c70042c22dc1206a0085847a0aa2029462b41b04141a93fd401c,0x85845b82a9ecb71c44981422d750154624d36aa026136ba804c23042a7c51a6de30ab415aa89165ea15682b5514b8284538259a6d58297040d52b12a881020,0xd442a882305e918ac4212041d3a8897f268421581169d6faaa2b102028857e4c014766953a881a8857d4c20d036d10842b0d14f504b67b0073cad028b7042b8e,0x151dd51c60b86f1c42a88231dd441b9c6083b0dc288b6025182f486335c578c622d8463b51d]) (by decide+kernel)
def stopd8_25:=stops 40 [0x9e3fca68ff2963f8719a2fc38cc17ec038cbf181c65f871822f5207197b2923fca38fe28668bf143305fb01432fc60a197eb5e3fca28ff2863fca08fe28608bd,0xc10c1dec2b043beb02087ed60410ff455821fabab17f58817e4b23f92c842fe5547f5131fec56047ed612b2fd53c7f403045fa01842fe54c7f9511fd6c4117f2,0x255c7fa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 540 2097 [0x51581d0b09c7673a145258b99f2dc7040e5b4206a73a105d2f7884038842a820820ac63154678874dc705ea216837488e8b7f3ea3b89b88852d04f6f13b3708c,0x1b75510b2710f4f1bd4e78ef2d7a2513b3718c743d2c08460b9735e0ef2c5e93f3eb82ddebc4e310a51c51ce70cfa74441a8a39ae73a4217f42e80f51054fa83,0x7c2aa67f9c53a31c4210218217f41eb6100a0048dce29d480a202fb505d456074525d4467c4b620f5705112d2040a33e2182d3a02f60411ef012d87a981015ef,0x859082a8550a203ddcaf0288421540f73024258c47ba81ed600f674710261181ec658c551d884211423f8c115e631470a8f69189a315413d8845b47ba88103d,0x2a8ec4210803e4c0af7f5ea228c9607c7815efebd4407c5810284f2c7053107c3a5a78801318c0f8334620a01efe121614e83d703dec0a017b2780]) (by decide+kernel)
def stopd8_26:=stops 40 [0xbded58bf95f1fd4562fe5747fac48bdac48bf18bac5ea8b8ff2b63fc2ac5fc2ac08ffac0881fe096bcbf1d31fc74c117f2b23fa8a8ff5a415f5a417e16b58af,0xf386349f9671fd014a16e80a08bf9651fe58c7f16f305d8c16f2ec5bce17617e2de5d8b7942ec5bc1177385bcbb16f085d9616f2ece54217b2c23fada8feb661,0x634117]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 350 2096 [0x389e41f6083cc1c63111f048dcb846a38aa07d78dc40884210220f701f560104e786e242083ecbdf58c47ba81f4e0fa30aa25694703e7c21d884b181f3604094,0xf42a794620fcf09fa8e0e7c840c41fe42cf801260fcb5420d706145027509e80c03f1c3188f6083f0c0a4607dd815efdbc8ea9d07db8044e745bfd0fb3106797,0x833c11087400df04621dc52d0aa1b051c21070eb3ea22d82318a5895e2051c411823a08461ba8840d4414e1fb62a850a41a78c620aa1ffe70fd7154285041be,0x41188408844c20638203318a23114628e108789796c10228c44216044b6]) (by decide+kernel)
def stopd8_27:=stops 40 [0x2fcfa47f0c10992bd409997f2de3f899f82f65b47f04b6a5fadb8feb6e08bf1330d32de5ac7f9691fc4cf5023f8634c13e306349f18d384f85f8c693e31a089f,0x12c72fd6e4117b2ea3f8a78e2fc30410e3f430422cbf5511fc53e317e19318b70c114d2fe5cc7f14f2c5fcb88fe58324b714f145f8608a387b8608a047e860ec,0x221712f65e47f1719772fcb1c7f17]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 488 2117 [0x28c40801bb5414c0f11ed1368c4232e0823058ea01630c704779620820802c6435108d8126079ed5318c45182207c74050106a2a82a385a8877a8841541fc40a,0xc0fe8489eb8908abaa06dc5609260a98c61405c0de3b805c611260a99464b065c506f1d08c281276fab25870288a73ca7ff56208a3aac2846088082607a2fcd3,0x56096df0a342055880173080a5182127ae085620a204c400d184ac1020298165c04404a2005fd50068cac044e3055a2835005dcac1017f080177095820b10060,0x814dc23045c502b11ffa96278725cbf19c778ef2c425c1ffc725c6304496287782ddebc6382e20115811ef40bd7121158ba3782ac10423510a63bdbc46a08b1d,0x83757f896ea0ab8e3386ea5882b08c56144101ba7cb8817043714285539c7f565f]) (by decide+kernel)
def stopd8_28:=stops 40 [0x21ba5bcbf8ff2fa3f86086996e1821ae5bce2752de706496f38324bf14f445fa22752dc325116f2f63f860c82bc5c4e17e17e2e25f821712f410b897f385c4bf,0x24d44b79810c92dc32556cb75bd0c92dc324e16e17e1925b9a88feb7a3f8a7822fc113a96e19208b70c9045fadd8feb7608bf0458e5f860e8047f13a86e96e19,0x183e0bf0c118f2f453de17f3063f860dc2bc3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 606 2134 [0x1be5b0e0d43705621188b9ab4022a3892c60ba7411108171112c282b08c2d456513c102877cb85370467177a15bba781b846252c2305d581b9442a88230dea2b,0xb39c7441bd457a988a00bfa38828e82b0dc10a27b8e663a20dea3b005fd1c28c6236241c571c41b88104c25dff80883705315fe28f628b6318ce20dc24c2ff76,0x5fc19cb8bc14725d17eaa28e0bbc40a3de7b7ab037040a14b808180dc424213d311b8079745f89008279b82189d4960206fe9cb880818006cc518ac5608467,0x8015308ce6f8bc0d32ebbb7448931002ee04117823a6ea212fc10671048386f2e86fcd7a88141ba8e0820de4ba45fc719c77d477050ef0ce5dd81b8208c77055,0x89131d10054c2ce6f8bc2d328bbb74740b9d476144510034612b12a62005dc2178874d83388031e4222e080b0400a98105e5017f0e83a5cc13ba8ce24225da3a,0x253034d38c36d8e2a802fea4d582118aa2013011582005acac408a0aa73dd57540ce0]) (by decide+kernel)
def stopd8_29:=stops 40 [0x4bb209045dce2092ecb104976b7e08bd9911fcd4c7f3ed045e8a7cc797e29f31a5f8a796397f3163f8a7cc497e29e70bf3bf1fc307f17f30e3fcc28fe183e0bd,0x8d4cbf5c11fd704117e1a61f65bcce8ff3363f9429c2fca16664bf285045f9429a997f32e3f942962fcdb4e16f32a3f9b6822fe71b697f3263f9049c2ec2fc82,0xf01f65eccf8ff48107d9fc0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 551 2164 [0x12effea33c00f7092b0435d37e2067017f0802a61582800f72400bf943436d170b6fa00f700b909846234da88480401030845b562a8e9c684600bf85298ee050,0xbf42338ef1dc50825cd97e210b519e007b8d71560ffc135d37e21001ee4a9c093a8045607fe0ae5cbf0dc09c3cba7fe21bf35cf6738e883715a41c562406e61a,0x17e84671de3bcb047782cda52cdc0a0d47418e09462b25d22fd08ce3bc7796084bba020607ff1c97103bcb11de0b77af18e4b85f83bcb1de0b360ffd08509748,0x46297044118a5c13d8351d06a2108362e0840843a1188744214c6225c77258a055411782a8855154763182f1c1112d5a1090287401530221d003dc1188a092e9,0x103021b86981269ed188093258c60c7c1ff892fd25c10771102cd97e23192d17e90865d00818a30064c29d411d0638351d882a84118903b1c40d4481d040c710,0x150064c099c60cba0]) (by decide+kernel)
def stopd8_30:=stops 40 [0x81d25f8749c2fc2fc3a4bf0e9285f9b78fe1d26de5fcd287497f3463f874822f43a4117f383a4bf0e9445e874842f43a4217e1d360bd0e98c5e960e92f66847f,0xf1e71c5f8a1e72fc79cdbcbf9af1fc79e6b4bf22d385b916942dc8b4117e588b4b79ab1fe6a47f22b305f8c22b2fc8ac117a45610bd2c4565ecd38fe1d260bf1,0x1e7304f8c1e727c79c117e8879cb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 466 2170 [0x11555116fe7d4770dea4b45bc574e9e6f5056305d59bc70a2114620dc231582118ac146e140405230455e080411c629620e90202d18ad046538eab10ed442154,0x9e2dc7121d51c115854fa88230b51582283510eab8e086c1a880440a050214eac0dca335c108560a3854280e208c41bd4560b3c3739c96aea7b2d821e9c42837,0x1023b92c630440441762b8e2000f7014408562471885202880bed48fc10104b751470477968551d890c6082a8aa00f7804521547621148c4cf103829682a7802,0x420891c620d71048dea20679c62a86fae518811056118500e8483808841886e0908819eaa1b86007b8631163801be18c4508c55]) (by decide+kernel)
def stopd8_31:=stops 40 [0x85286996e1ae14a5bcdb8fe14b20af9b51fc29410e3f422c294bf5611fe6cc7f9b11fc50529c3dc5052943dc5052823f4297617e14a132579ab8fe1d614a08fe,0xa5dae2822f67147f9c31fd70c117aa0294bffc14a5fce08ff37e3f852f82f4297c17e31e14a5ecde8fe14b70af9bb1fed05297e08dbcbf3551fcd54117f3723f,0x8e822ec474217690474bb2c23]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 418 2183 [0x51dc53043188a31d08c2824216a2b108428e0884a38ac42471829d4408451849d44118aa4b34c15a07ff51462b54cd729ea28c146649884ac2822318805052df,0x3e082304408a74c023302213853ab00a5c06e73c13f6df0446701100a5c2140853ab03701102226d10462b10dc230a34630520dc10559cf0e2918837890a13cb,0x8125892e31fa820cf4854b46a7e9e9a79c652611841a09001ee8e106a18c5628e152308b6a1068c60881441a318aea0a15822e9c65275121048104851b807972,0x970dd4bc531de5897d6724f5c166d2966f513e0291425a4519ca20586c57a8e141751da88b6089462b077432e00adaa28e08]) (by decide+kernel)
def stopd8_32:=stops 40 [0x8376578dd942bc2846ecaf1bb045f8dd842bd20dd95eb8e3fae38dd97e6e270b7371045f9b8842fe7247f9c71fc474d17630474bb11d385d88e942ec284474bb,0x5eab18fe1cbb09fec1d65fba0eb2ff107597f3a23fce78ff083acbfa41d608fe0eb0410fd5c1d65f875902fd7247f5c9085f87585896f39a3fce58fe37668af1,0xb08f97a80e28bf0e51450f71413e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 383 2197 [0x72dbe51828b514711b880fae2a86c4020231890823f8fe3154762108408b8fe18ec70a0b1d15cb6a988b5c6dd0210250443a007b842a8845047400df1c6096c1,0x821188778326251c431c44b4035117f82e9a1084193a1de1099ae27d0842a8aa08e82118810442014c57005bd298461b102b188041a8aa0a38c4096305538883,0xd318c282028027ea823389588816a08ce538958027e0e20e94044be8ac46a215c124d08420d2310234ca306a2005acaa20489c71002ded8c54cf440841bd497a,0x80580456158554706dc53024c0]) (by decide+kernel)
def stopd8_33:=stops 40 [0xa5ba409f2f5204f97e9047cbdb05ae5b87cd82dec04f97b3b23f87289593e80e38bf09f1c5e88f8e2f675c7f0f98c5b84fc62f67547f9d31fcb07c96e5827cbd,0xe5eae58fe10b5cb70f9085b84f842f427c217e23e10bd9df1fd0247f2d70cf2dc3e433cb709f0cf2f67747f9db1fd216b96e903e4b7481f25f87285896e1ca13,0x8fae597b3ca23e5e88fcf197b3c223]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 386 2207 [0x2b28251dd4104318ac480410c622d8a28c11208c022b0c6082b8e1ff50467560a3fc6a1fe210840c7158352bf0638ac4a38ad54b750503a8966d02b453823aac,0xb15456092f2d88565b04a315474f65b39e00cdaa2b044527f8e1411d11411d8aa215441410da09344d530514f6914745344d5941288019b081a8aca21046206a,0x385114762a82350ff10842104621482310af1084240ec4215e084070400b195442bd54142bdbc48452c4810af4089470415e213e2102578813d96ea3b1021be5,0x15044a]) (by decide+kernel)
def stopd8_34:=stops 40 [0x3eb9a5ecf684f97a13e8125eab584f97a13f3d65ecf484f97a13f3ce5e84f942fc28427cbf5cf1fc27d734bf09f4092fc47ca17a23e25e5e85088f97ab047cbd,0x99f52dd7443e4b73591fd7447f0f9285b9e08fe1cb68bf9f31fe7c47f0a10f92dc39446cbf9ef1fc397213e13e50bd09f12f2f428427cbd5813e5eae784f97a1,0x4fe8ff3f63fae9842f67e47f0f93592de7dc3e4b70f]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 338 2220 [0xe80163095e20a0d4e788dfd5d4568558461ff51095a09b527502a8812850571c4144518ac0b6f8e22d8710228c5616388a310ad0294b1074aa228c43182212b0,0xd401be8e15d318c64c63105b043aa538e0263b550a0e98c64263188b6ac422a875589022750037c0515a48c4203950ab0100e1185561410ac4b64bc038856213,0x6a24718850218c420954f608e88115936a0402f28e8228ec1545624082b24d08c740a2048755a1020178263a240a130132]) (by decide+kernel)
def stopd8_35:=stops 40 [0x7a28a10bf4828a5fd068ff4163fd048fe16246a5bd038ff40a3fd018fe81650b7a011fd220597f3fe3f917942ec2848bcbb22f085da422f2ecb117976baa10bd,0xe65bd0b8ff42a3f9b99a2fc61b997e6e608bda131fc514d17e30514bf145385f8a2942fc284514bf5d71fc51575cbfa111452fe83c7f145045e8a2822fc51511,0x5cc217e905ccbf2c2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 419 2235 [0xe7ab0fc06e335d5abd470a239d23158208e306a241188f609d443a28e20f62a8e8a38aa28e2154551d9460aa8cf04421d0037d118a5895e2028aa3a20402251c,0x852e767047558fe08d71a8ac2a784614a315822bc42055043d42ac0042d1c2a14082095a15e070443cba03f488e8b7f3c15bb87432e0537056305d5a06587154,0x17e70d3b1042103ae08ba77df88b72da1021ae36f2e6f539e3bcb1297378e0d44a38a39cf9f46c5084086b8210fcb6840d4e75ef35ea0823a28102e22a92c560,0x150dd4400a58140aa85768014b0c616389594e0029656001be028810b92ea08958080226]) (by decide+kernel)
def stopd8_36:=stops 40 [0x23f756c27f56c2ff504c97e4ee3f8f49a2bc60f495e3d208bf443d25f8f4842bd20f495e3d238bf143d25fd0c8fe2e668bf182e65f8b99c2dc5cca16e2e608bf,0x9dd45bd0f8ff635023f7509593fa84acbf56f1ff5021c7e845ea2fc357517eada3f8a6ea2fc49f517f43a3fd0d8fe2b51a3fc60ad47f8ad470f715a8a1ee2b50,0x35b085fd108ffa82c4b70]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 501 2244 [0xc3f891ae18e8029618c400a5801670208044b653d411017b6bfbc42e0aa9ce274a02962d4107f15388808220a3a02962846082a582a8ee4b802960467e1b0f44,0x412df5601c5632df5601c4a311ffca30a1d17d2e6088e7055946a201063894b8e2f6a218c9758c5515e2a881408ace312b0484208c4208382a8ac425ae89c044,0x19d5828400a5aa08959ae3fd386698ba811041fd404568fd7e7b381fd0edd1304c148c562a7505c1fc14c2df0147386264d5eb8e85975bf873c2312b4c983e89,0x84081a884240d4425620a08ac60821bd5c705ddc53d718c55105be3a256208405238c11d08c28ad21756510221084d1885228c400d1a38515a14840052d506a2,0xbc710840af1545620445da00a5aa2b15887441188050098c60c710741182]) (by decide+kernel)
def stopd8_37:=stops 40 [0xc7fa251ff508d97f4463facd470f7d5909fd590bf5711ff502346fea0470df85a8bfd1a811fdaa415faa417e16ba8afd40821fa8b5043f576a2ff5102fcd6c7f,0xe81a70b740d045ed138fe2871a3dc50e307bb01438f7182871ee2810e3d422c516e1aa28b7eda8bfd470d1beeb517ffb517faae17ef35143df16a2fed6a2fd5c,0x8c45023f48c7617]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 584 2260 [0xc1a97f8ae389008384118ac4089f043bc40bc70131046088bfc40c7053112d5427045fe0810435c4f887788d7427d08121105d71286aea08a112f5c402ac15e2,0xd104625627451c621d8e2b121090d4104aad0805d46b92eaa0089adf4a3823a60b85554d7154112971c40b8900839471211b99680cb800d981a92d59c6143a38,0x3750131046089028e1468851ae8014b2460b9568461968aea8a3e84e954e7806f90b0440a402964240a10a5dbe946258c30d08c014b186d4128c40261182e81,0xdeee2e6f97304286f94127050ae0810435c42a9ae20044c08231d43b510810824d0a710020e017492305c9b5580a5841080a4b1887638aea24020e11c621d12b,0x422dbe03f60df1228c5504a31c11095442229c1013b06e8b5c7d39c3df41d145fc42ea3fdf8e14425a81c03163a2e900bd823e382e813de90817d7945324d130,0x378201872a8ef2e8dfcb2e91bea1be32cdfc]) (by decide+kernel)
def stopd8_38:=stops 40 [0xbd099045fa20992f4cf47f1a91fd484264bf1413260ef6028264ef1413270f71413208fdd81325f99e8a2fc50d497e28264a1ee7de28bf2311460ef2311470f7,0x50f7144465f8ad857e7f8ad83527f8ad870f715b011fb45228bf3f31450f7375345f8c3752fcdd4a16ebb237aec8fe13260af601325784c9c2dde04c96e13208,0xd83525fec045feca2b2fc85f617e2b61a3fc60ad87f8ad8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 674 2278 [0x8220c116e81600b388f433db880e8a31035102283aa39e8a05eb8030623ca87fb7093d7481090880b39096e81a82b9c57ff7cfff505e087abf86f831c28145c,0xb8e08df8145504623ffa1d55107a243a823154551544070cffe9630a054718837820a5a1dd03ffaaa0a963504ffe7a3a08266fe1bc9600fd8dfd0351d040b1c4,0x874d792c0a0711e30182029e4477c318aa2100bc751512239ea88a825ca254d18209e92d03ffcf5022102096082239641a1211c716e7b2d886752c55b14710ea,0x10ee2027e114b43fa0167bc420aaa884b710246f18c281554420433823a08204420d000b388fa8841551c10b7a7d7c37a5743b504406a21084811e71e8350382,0x7c7db9ae249fa189ae84153dbe08b00f9ddf009b0543a175c47a106d41a82212dfc15fc033dd71fd7beaadd1eebd38622f51e510e1d443be0a1042e51d18c197,0x2a08fb82822dcd3441a1be55af2c287007ec81082202032fef88c7112c10adf5614552df29c43a6fe4b011eb2f44aac038a0d1e8a751ae0283d71]) (by decide+kernel)
def stopd8_39:=stops 40 [0x1468f72c28c1eec0b0a3dc616147b8c18a2dc77c516e585023d5216147a9108efb0d17e33617fb0a16eb3616fb0217e93617e4463f911ec2ff615f97eaebb0bf,0xf1410e1eef05043dc504287bac1410f7140821fab8517e28817e28209f9ee28209e9ee4ce3f933842fc204517e905183bd20a387ba47828f7482811fb45a3f96,0x4428a1eab110a3d45043077b01410e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 736 2299 [0xde3a807ed1c966fe210262971208c2820788ff8f440a38098087a9098da08fd82d44290064e5da21d1fd1bd00fdb5d01d20de3b2e5f7cd788dfc42088b2e207d,0x12132102a8933d20b735c231146266d333429d0241e11600fd877c05d00ff2983a6f106f43182875085003f646f8bc5c5d45182857040a2828965d737f46fe50,0x594e504930098c3aaca72e66bc0df2fda804c6b7a1dddf11330a8740098c8d7a47393f899e7ee59c62b8e090b8424290064f6f8e86f58c101fb0027e2828961c,0xf93fcba2588ffe21084aa62608ec110098c20d1498c66a608ec4205f4058ee9c8f028220098c0206288b4c026c071060b1d802f623c0a319698db88514c9364d,0xe735dd018311e5017b254c7f041e989968a4084844d7425b9ffea1068739afef89ffc5e9af94f51140a2f3f88a09404ec21702d4103650de3b805c619f5259b,0x504210342310b4110608b71058e802f623ea16dc40751c40a7f0423343b431889860a28aeed05471a0965c2d401a300c58440068c518aa4fe50118e7bffd205a,0xed4aa2594620068c1aa8814ff50a05415630a118e9826c631029fe3849a1da8e22699e3515cdaa7160ec045c00d1838e09e89e08261bc77a92c02e31bfaa8ec4,0x33cde51d94e5045e3b94da464a7]) (by decide+kernel)
def stopd8_40:=stops 40 [0x7b8a0450f7582811ef08517e281703fc502207f8a05d0f7140824cf71af1fc6bc117e27628bf9c28a1ef3960a3dcd747f4428d1fa3110a3f510a387abc4428f5,0x7aac1408f5842811fa281703f42245023f4502207e8a05d0f5140824cf51af145e8d7822f46bc5023f45021753f4552047e8a0468ff182811fe2811c3dde0a04,0x97145a84b8a2dc502347e8c1408fd1408e1eaf05023d450228]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 724 2346 [0xb710246f8e14105a8030ea85013018e1bdfcde552c140fecfe8577c44e30476208c0d06fe0b1d802f623e39540216e027e5539e6fe3b2814013f0aa73ea6fe6c,0xbfa14715fa8ef17a19ea78dbbb487f3d4fa70c45ea3f310e1c7100818024c0842f98ec04e310a7e88b940f760e8460a00f8e526c7120a7be2202c74420aaa884,0x420fbe0126042e6f64c760ec7784ea203c05ea202f07da8a9e5d16f8b401f3ebe01261d71d9bca153cd70582a7971dca25bf51de6d0068a278bc4d94608e82d1,0xa28049bd10de2c0da880187088297280d456097d3d284f39a2a92e5386f1dd5aa88121b070058c663e8867bae9da07f1020283162f8f1fd135aecfe8626ba28c,0xde3b9af28e64b0a1c7f447436ff7fd153dbc12273bf500d1c2d676f77c00932a729fa386b9697337a771053b1701870a791b95a503ddcdf505007aa8243e453,0xe50de3b8bb973301870bb8ee1bde307d0113c448bc045e054ca770d10ee3fa37805c640748378ef2e5f7cd785d688b6d097a8a99ea13d09158075d1c1ff9350d,0xc4859dfc29c412433bf500e1c2c5fdf0024de998ee6f04a030ea9cf37f77762e221bc061c0fa9182815529c4123f3bf500bbc2e5c5df009303f946851df33794,0xa8bc997353f81319d9be5745d03413ed52d72d0098c2f29b16ba42496024b08ee1bc63047f0de3b8027e2a133894d725874248e025f0fe86310210171f7]) (by decide+kernel)
def stopd8_41:=stops 40 [0x798c147f8a3868f71828e1eee8516ff8516e59228b77828d1ee31e0a3dc55c2dc39c516e28a183dc60a287be2145bda145b9f88a2dd60a307b8c5828f71590b7,0xbd5028bf21f1fc87c517e28b64bb1448bd1448bf26b1fc513597e289e4be18282b4f71826e28f7cc28bbcc3051f778517f7860a3fc6c47f1b1145f8d88c147f8,0x76145f9eb8fe7ae28bf5028]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 861 2398 [0xd58d8cd3d82e71686f966fd6889832982eaa7ff05fc47b42f5985057f0930401670ac16564cd7411881f7e6208c24d70d1746f83a7b05d426d52d2eb969caedd,0x4aac05ce74c170cc3342b43a80060c5115099ca8156095380cec299ef0417598aa3a22cd7cd175cd283c1a3d5ab8b7a34f68d7009b7b82546f750076c0ba5ad1,0x8b6134f617d29be44ca16903202651823a7b28cf740a60b0059c2b35e395403efcc4206c86ce6dd68b86f821f60b113da5171d54ea735fb6eb45e53631803060,0x45621d40027e282e84ce543aac12b301a585311d075dd3598e8bf88a31266cf6d46e36d56e79d45508a9090908b9123e44f6214f539c5c12af7ba8038e05d0be,0x89e84b7f47dfae02f62820474110227bc6dc33d12a60b04cc350b5a024748844059c84b7f4280b38a085ef2a57c4aec1d5955b808df8812b70189893084ea6bd,0xdd72a4cd28d05802ce158975ea207de42669ac1a424d4105600c18b504930502ce899ae84aec47ab1a8042e0edfd04b5c594115d30d40d017b135a83a34d7108,0xfcb4026c287dc12cf20f7f43a5cf80c181154420c4082a2404ec0126f5211dcf8030610831035004fc2098917ff159ec9335d099d9305c2609658096c81ba9a1,0xbebffbe1ea3ffd4dfea082b4204ffe1fe5548027ef704b4c0306108270c051c6fe2a8510b9ff7c10c1480a89cf9e1a2089e8403042c477df04304027e1454ce7,0x65dea38d4cda828750b147065c2a65ff3cb57be8444f421f43ad4ed0412a29003f64bf809f95f04dfc4e7b7c412df009f84217abf879b5102bfa4026fe273d,0x1d82c6329c045c801a30608225d641a12047418e08061d6a7688a228027e097e70ff2a65fff7c4273cbbfe0971804fd5]) (by decide+kernel)
def stopd8_42:=stops 40 [0x46823dd03c7f9c3064f960d72dcb482bc2d4b15f4663f96f85d8ef842bcb0ae96e3ca58bfa311fcb0bb97610258bf4858c1de9060cbf483be579609d2de8bc7f,0x8fe59417f4723f961b92dcb16c97658917a58917e5862cbd2c4f25f165db2fa8dc7fcc58bbbc58bf21d1fca947fa351fc60c113e30608bf1df045f9608d2dcb0,0x147a3fd1d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 424 2311 [0xa3b105508679460bc10017708421154ac05ca3503a12dc44bddae1086012a44e7a0979820fc2e3b04518898ec28e094deb8ce0b27f17809b067f1002ee12ba88,0x609411321ade0209b101bc125c71b07629dc098fc020b889bc05e087a20f61b406d5440ba460bc10410ff1084219e5182f0446d12c17a0255f1b04918ec04106,0x810568231082b1084210e8af8b8179c0e284b711333278427898ec506164132f2b0264708105185904cacac990d5109539ecb6ad155bd0277c4d8c6142304d94,0x9e4896104e7aaf89a783893c216d4e0d41178801771b10562b4138028e61644d0c1187f932984993c4c964f47f892238413818267e0c6f010ae42102744f1038,0x35102b1056908487419e91fe]) (by decide+kernel)
def stopd8_43:=stops 40 [0x307463dc22e316e12718b70d58c5b89ec62dc884716e7b63f8a6ac2dd20a697e29a08bf14da412fc49cc15ec049caf5231fced47f127785b893822fe8fc49cbf,0xe915e16f92316e26f18b70978c5bd21ac2dde028c7bac0518f70412718f735d045f86bc62dc206317e923183bd23c8c7b84ec62dc746347b8e8c60f7603a31ee,0x19a31777a317f48e3fdc8c5b873c62d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 445 1249 [0xcac265f084048e644cb60426576bc7044e3044a310a43394f41123d92c11144328182210848f65b1084228db8aa3a25560aa08842a803469711108801a32b011,0x55128f0093470999d5038062c7451331896184826b7a005ec478845b8481ed7485e229d582ce7364b8e76a386c957c85ce31584cb613af1e880f1021547444ea,0x5895401a32110ea51e3fd41265f0824736b822dc550491dc227a32e242104cde5511237a5c368266b5444cae10034612b8e20906dae1181a8e7a120baa21d170,0xcc3a856a9c267300bc39ea1be6c156118877e38aa6ffeaa8899cc0d4363b925ba5d54010302d2a749dc92cde931f9d8296837888084b9741bd0496677ef88c71,0x2a2b043a4cfe11243899ec8b711ec113378109e59584cee1d4874da0558213c72b099]) (by decide+kernel)
def stopd8_44:=stops 40 [0xc717e1aa0871fb49238bf5dd0438fd0427a5e8213d2fd109e97ab063f9bbc62dd49c7f4118c5ba88c5fa928fe37318b72d98c5d928c5e928c5f93cc62f8f747f,0x5f8e1972fc22c10e37422c10e3f6934717ebbe0871ba12668bf181265f840932fd204997e3323f9258ff4963f86a822f4354117e1aa88bd0d50857a40d52bc92,0x45822fe704593e11610bf48116]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 490 1269 [0x68708990c08bb50da13ef01884212a86d0ed442aa6ffe884f9c7a203c40aa2b05515822934180c014708dfd1333aa21d8e2a9bf86aa2b550068c226630209443,0x2041021d01736be208ec431846de043aa632df1c236b02400b382310847bc5c4210810187089708c551256118ee07a043bc71134380f15624c864f03d5436082,0x5c76adf46f0485932393c2693212b12a84d26108991c2e91b7878cc281e0437d4483d8ab603c5e140712c1268f0882de4d168e11b5841bc0588740437dbc1210,0x9fc420aa0175afc708ddc3bd417d7cd7407fd423735451c428e204558ba77d7d0c60a1544297ba28c420435c01670acd7a88415403ef08c41bc6329d2b8ac449,0xa32bf102237307f8dbe3a3faafd03b1cafc10ae04d3608c43b52aaa2043bafaf8bc4209a5c88e8431846f6a88]) (by decide+kernel)
def stopd8_45:=stops 40 [0x1071ee3b61071ee0870679fa3ca38bf1771c5d8408e2fd20e3077a40438fd488871fb6010e3f44ac717e11668bf181165f8cb8fe11632e5fd2784597e116089f,0xa16a8871da16a8871fbf110e3e503d117a81e38bd440871ba8810e3f640e2be40e2fc2d4715ff07176107183bd8041c77820838fd441071fab8717e40717e2ba,0x2008e2fc4ec717e8871a3f46221c7ea29038ed452071f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 651 2471 [0xa0c3322285e03271022075ea2b51cafca219c440b0435d0eab86659e28562dcd724cc9986a4506d5113f884a39542043b6febeade1542014cca945bcbafd43fc,0x43b02c74a7102806ac95b9ae73d50a1b81403564bd411885ca1be5c77a8ac23e2866961fe118837a788463820bc5ae146313460081a3890c621dc6315476810a,0xd031f4add0814f04a38810c13b482310eca308c91146084b8030e04d58805e21dc2310843b1710842041401731462ba82aa738958035604c96538d40f6e03561,0x2c511d5044298eecf4a5ab0ff1d308c4294b271279bc48400b980a21dbc620416a092d060a218031dc099e2229c1120cd745b8a1f831cc2082c417831f258ae9,0xa2bf24d0ba12b8e2a8556264d231d8aa326518876118840a3882802e628c560b941338c571c10513c18fe04297a22e1189022a81828960c7b0205d442906b5d1,0xe550328c116bd4afc5602201edc514c233eb8080db9a629ab004ea2a8098126b1881742f44c1303608178b8508c41b40ba279ab0362a8840b8ebf5f86ea02629,0x2a2147114622dd0a2da9d0aa09ce0808192b72de15428a]) (by decide+kernel)
def stopd8_46:=stops 40 [0x798c1c7fd288fe0871a3f46021c7ec20438fd043b81fa1120871fa0880e3f423410e3d42ac10e3d410e1753f69021c7ef80438fd8438bf08d0438f70ab0438f7,0xca16e08a1cbd0450e5fa22872f69647fec38bfa571fd04c717aa0717aa0717f4aa3f8e2d92ec90e2f490e2fc62c717a4f238bea531ff30e2ef30c1c7dde1c5f8,0x2574be5fd8a5d2de96ec16f601043b4a1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 736 2355 [0x3934589b4caddc6a240223be22174b5f198c7705ca3107fa3d1145f06438153a04af88874112f4b78ec10ee11881f49a7c2e1bdd8224b05d41749df7ea84a1bc,0x5c061c85d80819df268f3ba154f6f1258a379df149de39ea040ade84943c24dbed7c044de31821382c5c1055d4770de9e3b96f29c37c70518c89b6c4dae3d041,0xaac2e9dd06f8fa52d594e1bd3e5c4226eb0ef8ad4bf4040c28ee9708ca71dcf42ded148a39823049b5c4d66106f0061c2137390ee1371958801d70233a79bc48,0x1677f721d58cf4937996b885bf18c67e4149754401258a3075cafc9bbc896ada090524d5154116b812f90228fe08c26db5456f13d434331f147b04b8045e19c9,0x7fd41056022005cc0d4afc1026ef1351aa082b006ad535d7f7247ab67659e85504e74042e35c5ea2160d4756bf381cb78fff93ae816239ede818fa56e27cbe70,0x9bfc24df6009b204f26f70200b98dfe934afc5509fdc051c9e27f8b93338026c5268818fef2192610b83b105c7cf70e2e24028114193a78a3fc6a1fe21084118,0xc0c84ff0b7f39bfd16bff5f9ce220ff80cb93c5c169d105ce728b5ff3d8ffe721c0325c3fe2e7a57e0897a27887f884210461ff50415d443259b95fb4d7f6f04,0x78528e204204ee020810810819e3bd477510a382c759e071ffc24392c326c2e29006806ac2229c1120c4f0552bfa881088138591383815ce90b966a4fca6bf09,0x40a382818e218c562551138]) (by decide+kernel)
def stopd8_47:=stops 40 [0x2f425ec17b6023411fb6010499fa4fb60bd27d045e93ed8047ed8042ea7ed8a408fd27d1fc9f4117f6034cb70d7b05baf08fe37a378959827c609593e25608bf,0x9d2de704e97e10288bf441625b84ea22de9a47f4920af4825a5fa4f85da8b05ea8b05fe6b05ddeb05edeb05fd338fe3c360bda651fec782f698c7fa611fed58,0x9035cbf9c1625bce]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 412 1355 [0xc9c28550a801632a86ea0823a1182020a760809c3d6fa7d78213b04318ac4a38286304414139189c7c4e36271702ef5e214f6a0744e26a81ca5b82aa0d44251c,0x6084210eea21de23da0368105671882304553d83a1b551470da07712041183e846008190d44289cbc6e38aa3b92c125c9c3c212a820892b413958638aa53ab09,0x886f939995c704482339e4e86409139f8e7273b5feef5e31c44d4e142a89046082f06392e210842104e6e049ccc3b06a08aa58f40197206a2553d1089c4c4bc5,0xd186d01bc109d4c27b8e13a789d2c3a21df51d93f8204e8e48c3682ff01017b11f1c11de73c9d0c12effc0441bc273f0aff147b4139ba38221de139d857f]) (by decide+kernel)
def stopd8_48:=stops 40 [0xf09d2dcfdc7f081044f840822fc105896e13a08b709d045fa48457a48408ef4811a5f85886e96e13a1ba5b9198fe91054bf9c1024fa413b2bd206996e9035cb7,0x9c2fc9347f48e8af49f8bfa6f1fd20f097f4da3fa4f05ea4f05fa418f2f4205e17e54e3fa4b857a47970ef481ce5f84e9fb96f4d613a5b84b84e96e13a70b70b,0x81a712fcb2c204bb081205f840]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 730 2517 [0x4f480a86a2a8917e2a9e3d115541a8877a0123e027a1bca314b8212115b462b0411d04411885515476318ceefa885c6dc41095456f1b7044527f8e1411d1023b,0x6d1c12fc378e2044092612e09017e2aae414ae086f28e0820de4bd54704550520408bf155313d47743bc339740ffea1b18c4118ee0aa4fe3b92d97051c288508,0x30e80c5817967f1d074b98277519c484613475002a6119cdf17cc6eb8ba00cd89728a133a05316a789912947122fc556c4e14b608735b889bbe5e3e22dc4f006,0x58559cad00b593baa1215ee228c420ddbea231084cf9360ce242325a3a200a9859cdf1784265d776e8e86669d4769531022178200bb874d8338d41aa17408015,0x63b8033610863193108231082327f13a63b154016b0aa21009833c560b99d322482ad65600b5829b4409165c47405ac3188d715cea434ce90042c0dccc89200f,0x4290e6a24031615730149fc0054c284435caa3364104810a439a8900c5855bd1c44cd7ea0d440aa08466b883d8840d4761bc4208c40d4362a8e8208464fe0aa,0xf5856ffc05e38ae515da60991e85c7f33a42310545fa27bfd09a98ffc28aa00cdaa0801eea8293b501311ae819e7f0054c908746a20063c24080b829019b20a,0x54016b0220054c53a2620]) (by decide+kernel)
def stopd8_49:=stops 40 [0x8de842bc794e17e3caf0bf1e5a772fc7969d4bf1e5045f9bc9c2de9cc7f379045fce3792fc5dce1762ee2f25d85f8bb976f05dcbb177045dce1772ec205614bf,0x2fc36c4fcbf1db0db2fc36d78cbea81085dd3f8ff4fa3ff80cf2f69ec7fa791fd784117e1a619e5b86b86796eb820679de1033c6d4ef14b0819e77842019e77,0x441b610fd3fd085f84a832dc254216e12a10bf5c1b65f86d9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 533 2537 [0x5e0aa2154551d8c6338285ab0054c2d7c6315c71141a82204016b02b0974b5e84671406cb1de0bb07ff1c28251d8251802a6045305c9c05ac9d1131ff88d70a2,0x2f623d085ba0e85132dbd9e2252c411cf1705dabcb12e7cf2f382ed5c4e310eee30da18c43b28c1aa0111b1046554ba0421d08c43a2109e3104621dc42815504,0x210557a18c52c4af10215d44210c62ba8aa7b74e388f7504159460d44241188f7098083b1110837e5310c609a61d444c11d82c517fe88a80c04c6311356e5a80,0x211352a486ec57aa8810562cac11354c231296ed4725a04050a844082b0e0100ca222dc560c278008582a422a85571c157f08506e3889750aac04104157b028e,0xa3889a0159302215455112c678af35c442608551085788421233cc2822710b4e8bce505e8563caf08c14c27449f388af0042c]) (by decide+kernel)
def stopd8_50:=stops 40 [0x85f853843077b00a7087785382087e9b0842fd4ac217e4fe10bb5c14e5f8538da97e29614e5f853902fc29d794be0db0860ef601b610ef0db0410fd0db0410ff,0x4b204fc2085788a842eef042f6f042fc2f4217c17210be15d385b8ae942dc574117a2ba08bf442ba5ed428fe2ba27e5bda085eda085f8ed89e96e12e10bd0970,0xbc40bf0bd205f05e902fc2e4817c17240bf5c409f1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 561 2563 [0x10415ab215e204be8215a7014b723f041052bd218c22d1469888f4568c6bc715414896913402b3e0308c4a982b3640a289e5486a229d130962b2e5ce513c03aa,0xb3c44b110857eba8e0adb84118ee3884096695e0a45096912633a2620586c55ea3f41188a81056cd1c2820a02204342b5e1013823a0a0065c088837d67891f88,0x48b0b8231d4aa00bba3878c8550227f01360ae780933d08c552a896215cb01829d434c045d1c42b76067889a40fa5969e2275050028ef51638a5a15c484226c9,0x10857821d8e1503b1c04d093b8e0bb8215443b84609b8e1b040e88420402c568e02629aa878ccc322c4612111c61e3350a555451c74586c2293fa8e00bb83730,0xd3115144f1087b006562d88114d1404595c0ab742c9e13c087b00216420288591c06092691b4590c065042163f1e85f8288f108578210221014230a08a305007,0x50569947fe1262296e011db32da268594c052dc023b11f50]) (by decide+kernel)
def stopd8_51:=stops 40 [0x5d5125faea872fd7043067c80857ae0410dd5c0821beb86d49f13b0857a97842dd4b4216ea0217aa0217e2960821ba2960821be88817f08815e22a40bbbc40bd,0xa16a8821da8820969fbf11043e48cd117a46610bd2334410fd440821ba881043f4209697ff0217646610bf5c609f18b89f5d20af5c089f5c08bf9cb89f5c88bf,0x1481043fc206996e1ae10b7452021d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 623 2588 [0x144980f47a2167b14478a22c290629e27d12c4718b5c0a21c83124fa13f510ef028832b79713e47820a0e902cd63d287b0290b2b84f410fe13e20b1e8b621022,0x944f93c934a26c844b044228c427c304f42d260374ca24c805a3c5b89f04100b458420d8201687090463bd0b4184f1289709f0065caa3bc11167f549627a0887,0x458e797fcb89f4066b9443811169f0192e38510e045fe08515ea8181d00822688bfc28ab00a1064b8e136822ff10514e041a169b0197fa28c140b4b8a28c4b41,0x5e03a0434cf028bf09f8e241c1a9e8fa9050912c78269c16a701438297c111e0c28bb145badfce3fc7c65889f0e781945993c4fd444b8e20423001dc2d461084,0x9622ffb7d022082089f4118876918840813ecf485228c70cfbdb2c57a28af0ce5106102c766bd0c6146181a8848bfc5b0c06512645ff2988b5f80ca2fc5fe02d,0x8df0146b843b28c420409f67a128c7051b66728d712c50351dad788231dc70a34c08ae2028c303511542519e28cb4b91f1140ec428c34ba81e9e84f8ef028c72,0xa728e7008b6b93cf6a228b3147190880b698421095416cf0841b04257f814698414715ffaf4ef028df092b8851b61968551da18c2]) (by decide+kernel)
def stopd8_52:=stops 40 [0x311fc714217a1048cbd840821da1120821da11a0821fa0820499fba01043f41041753f6902087e820841a7e920410fd840821de1120821de11a10bf08d0410ff,0x7a31610ad5390857e6085d842372f5d042bff042fc73c7f5371fd79c217a3c210bd1e1085f9ef8fea6a3ff8085ef8085f8c7842f54cc7f2c11fc25c2bcaa47f5,0x16bf0bbf825a5d96dfc2ed04c21]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 561 2605 [0x23bd3c502dce9621de214a58821de21483274f84c0f5ed44519e08c42f4b51de8a32c73c6311ce518bd128b83bd14620de118900d18136089e082224eea0ffea,0xaa6cbe7a0056c18147f88e89e59cf1df2e273c77a794e51f628f70b7592f50cb13dd31594798a3bc084058c7dbae002069620d81fa7851d843be5c0428eb3388,0x77a422dfe2725cb8ac77480d9bfa27b98f8b7da5c560a1dc0d87f84448877d44294b110ef4f5edbe2dde03c72d7102520ea700f1c1481920f5147f84f10270cd,0xa679905d8c801eb0aea0a42e67a905d7cac749d910215ea20445d6caea0a38c142e0e28cf20bff51cf25d0245f8b8189cbfca32c0d48f820993c4c290b0af554,0xc185527f10902efea884212011218c177b0213e06d0462b13e82305ddcac42040bb9958842042ede08c1a8293e914624081204482304112176b4705d9c251c42,0x291308a43c204771c28db0212e051ae28c5633d2305f504044a39554eae2085e4c062ba15c4215e0aa242242779178b024b0063c9a30e36a5554421333c48b]) (by decide+kernel)
def stopd8_53:=stops 40 [0xb4af0b512d2fcb6e415e16a5b65785a96d97ff0d17633e177f0e176f3e177f0a177f04bcbb0a1f85dacf85dfc4468fb19f111f7f01177f24157f2417616bf0ab,0xd5e15e16a10288ef0b5445a27385a967a239c2d4115e16a3111de88b44b72cf445b85ac82bc4b4d17e304b4bf12d385bd458fe084b4bf9025a57c812d2fc2d44,0x452081de8a41a3bc622907782905f85a9c2bc2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 664 2614 [0xa6444cb1292f7ace59bae0bb97c7058a0849962149593e524e05debc4292309f291f0840b11af0410b32d5a63396688163b35e0a8e2a88a46c2c4a45cef5e510,0x5750a52c204a51c08ef5f18c571c45286040a4fc052761095c70a4cc524612978297480a4dc20b4f5c97a1017b11e318523ea859a0823fa29334be5d2d7a40a,0x26518ac970480a96312b421081112ed182f06a088a31210aa3b1a821499845c7f0c771c295712f058ecd796cb3445ae36e2527e42aca54c2d7c23114a584529e,0x58dfe118ef102c766bd5fe29233dce306a201fc01670ac1295b05500fbc4231d1046092c54b8bb1afc40442050c70ff121024248c762042a88761188408978e0,0x9b08889963bc1760ffc2303d080bd88f8e25cf43bc408feffc0441bc29630aff147b41489a38221de14af857f886f948795d4ced029630252be1d9af40222126,0x7010116ac01530b5f08c1102c016b085e204dd4019b21017b11f1c4233b50ef1fdff8338877852c6bfc57d7c291b21dd44338877852bebfc5729172b120bf101,0x150a49cadc414ef113e47852cecedd7040eaa149195441188bfc420c484f91f1c29670c66768148f95beb81e2427e38a58aa5ff6f880a02870902084fa6]) (by decide+kernel)
def stopd8_54:=stops 40 [0xf4508bf9070af7920af9040afa959057c8a932bea46415f22a3caf9151a57af4c82be41a2bc6482be4142be409795e14320af5920af5e9905f829057ae4520ef,0x488bfb488bd5891fcda5117e4de88bda991fc775117e8846cbda971fd622387ba2c85f9fa8fe37e2fa28408df440b81be1128811be8811037d102346f8c4408d,0xe7445ebc4450f7c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 518 2634 [0xae0308cbfc484f94bd80a5dc52e6101c5f4c5b82aa14b7902aa2b51c40ac40a154414b58414a3885510226a44176236d4fd49637feba7d470db40a20876f97fa,0xc2310ef02824b6788aa2a81e2f4e3102b040bf18b713e531e297714b994b10a62c1d0ac1544094b785514715a18c742405544530e298314bf95a01141555102f,0xa1c1a7cb8afdfa92f04d34f4a66d6fa96e22533639f2e00bd88f8f94c9877eb82074f4159c339f2e8045c094cb80287062d752f08f0299304ba1de22ffb7ed,0x241002a601293b2b18e1792ec154e79792082c96535e1d179cf25a4b26ea0882829ab14d38a68c533e05debc432d38c103c965bc1f410c67b7c763f82e3e532e,0x791cf29b36be1bc11da9627b1084318a5e38a9d5fe1b08c9620ad6310237d440aa20506f57f814a19545515437828508431880153014d780a4fc90a38ec51c49,0x3c368631002d68e14a592103b114d986312390400b5841be38829470c620de14b]) (by decide+kernel)
def stopd8_55:=stops 40 [0xe70d72dd7ac7f0d7285b9298ff3ad17f53a3fd4d8fe1421ae5bce11b2fc9447f9c12e5ff6445ef6445fe6445de61888fbbc88bdbc88bf7488bffc88bd4570bf,0xea408834fe58d045fd55822fcd8c11775523fd538ff54a3fd518ff08106e9be0b806e9be11208374df0440374df1bf044fa0a942dea847f0d75eb2dea7c35cb7,0x8920d2fc810697f48834b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 520 2669 [0x28ee9339e45a55a0feffea00cd99c4202c13b29318c402f6473c24d04186f3ebbffa8a1cc71002a68e141065a318257f1c50e41002d60134d5635154405b7d54,0xe38a04d6720bff959ecdf910848df908c44fe841182a0c9ba4cbfd134045fdcaa20c97498c622ff0434da81c7001dc4bc01df02116f3a15c564bc0f1c43f8c62,0xb7953c1772f1a8aa2a88100bca3a08a3b426c231d03824409020178263a240e86f128322156928600d1c288a3106f8e20f60874437c70131daa851082310461b,0xe134779625b7b3953c166d2966f1c4518a3822102b18c34fd45bc768442089eb94162b038026227edb9429c4fa8f012dd07489eb9500892c5541705dcbe58973,0x7dd0085aa065ba03f8f88106e221df2e0844d9c43bedd12e020715429b8b4647c1112c0e246e08be88464b0a33c37b7f46206a3b92c9705e0900f389748dd219,0x9700b2caa07e91]) (by decide+kernel)
def stopd8_56:=stops 40 [0xd02ea5f68042ea7f558822fd63c117f4811c3fe902287fd57822fc155696f50116f50117f0a917f48817f481103fe9742fe902e87f855d22fe110697e41bc0bf,0x5e873822fc39c10499fba011a3fc668047fac8822fc754117e59a08bb85a0bfd1c0bfd00b81fe113a0bfd040bfd00881ff085d4bf202ea5f8baf42fc2ac5d4bf,0x8b041266f8cc822fc155997e11a0824cf70e704]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 865 2685 [0x442a170065e41b10542610c0597a27a2a0f1b41395058231003661008dc73a05015038009b02258300e56118a5c0414ea7a1440a010b013dbe3a3f8a3e210837,0x84a5dbcc895064e72a3b151b973d16e302e13c4a8cde82cd80858a8bc151584a89d4e54460075c30261f46dd3e8b438543e150a4596f39c0a86c004d80603cac,0x733ebb372a4b01523809e036a3b82d4b173c6a3b8c0f95a10151f84a8dc54362a1315038f45e003661412cdd431e4146c588efa9ce54862a3f239fea14738c0d,0x1152fbd00e1746258814b8104283756f1c5510283751c1041bc231fb6235169290152d8a95c54a602a4f13820eddc18230824254864151d8a88c22054362a135,0xc80d40119aa1437118c42220040ce0c97d28c5e88e325ea3b828972a6b00bc3d108cf42a4b0860adaf510541e36256228121523b9e0c138298cac415338a98c2,0x40e4c2153b8042cadcdc2a73030668f95378075c29e21fbf546ea5d0c617d040216112c09c43be5d47c11dea04854d6103514ba51f42a8810400d9825d1b4ae5,0xc22a2f06307e8f9e89e4e26c4aa1c9e543eb73dd01658554efc3d041183b020dc44b2a830bdd0085aa07edbe306e03932d74812a7f73807260a9eccf6e1fa0b7,0x7813b5510b485219e034770de5a2a8b7a254f62a6f02cd9b9df8465ba74596f8c2384961bfa21de1547b9c00bb7be154584420dc5e8c2181218e138efb88008c,0x5526569e8617c32f3d108550ed7408db9efa27966e30b6d7000771e82b7d718c40c704aa0c7a24b1373d400d79fb440c258a310cb0026c82a8f67ca9fc21780d,0x1dd471026fcd39af17825536259b46e8f094f421dc23103e9b336f95499d9bc0f140d672315e11a7096552600930acdd440784629d211826c43b946154b80496,0x10ee810201b79b322fafc2a973b08c4fe4632b2918b324ee154f90e833c10df6f01e78add01]) (by decide+kernel)
def stopd8_57:=stops 40 [0x2fc237a16e11a0ba1ee1be08bffc08bdfc08bf19b045f855bc047b855ac047b855f02fc2242acbf841265f849f02fc22424cbf201265f85584996e1560824cf7,0xff08d345f8c08d2fc234e16e11a50b73411fc23411c3dde046823dc2341143dd6046823dcd04117f56a08bf8411a5f846f02fc224234bf08d205ff4e05f844f4,0x1781103f42f4117c17a0881fc17a0881fe17208be0b90440fe0b90440]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 913 2728 [0xdaa57f6f2df0421f7a96dc88c5d810de20bc18f8e8aca71df2f1f4add0810de9e99e8411821bc5f507d153dbd0e8c5b84596f3377c4d82e3b824ed45ea028fe8,0x965c456022044f09c0c18c30535822ac198fe22b04202a11428144207d047a2317ea71d9704040c8abd2de8104d319c8f96f8e86f51f3dca7a86f04f9715809,0x2aa53897248c699dfa92c6df129bc6bf1027b06846211462057f98e0b170a27bbe8e30633c14de08af0226204d30425d836a21dc484ed0ef80fa08aa04632cee,0x418947100081825ea218c49df18df2b0369d92689ea6537820df5100126f41b7c934fe4c7f76318b94c72e590636c045b82892590428085bd7b4050240223012,0x4ec84f44f108c7789c7fb70df505e2b0b098fe9d42b42e72173c831ce4117e34c105064f1c2899e90ad092894f8e1467d45ca69c5685fa31c6022ec62600206,0xa85971789b0418f33bb3d086752c404c19e9d56204378fe8a30713f411d0de21df510a1021bc1f4e317bd4971d0de02761f7a821bea2b55004fc2f506f102504,0x50350a051d3783a210815446ff5100126f6df2934f1fc766fa869a08086f0772df110de02f07d0441df18f73b8a04024c85ab970a87f0a9e6fa88125ea3bc771,0x52e0dc40926a9ca32060075d1f18fb08461b9cb704ed49e50e91504608e86f8e20442f7406f0059c2b05d30aa109ef42e009f86a73d42ea63a6f01153e7c77c,0xc2208280eb80a08b786d4500bdc50a9e1bba601199031fe23e501d77a0fdb6e9e21817ba3d264c4086310291096064140853ab03702850230c0512052d274f28,0x2896bd412a96147fe22628e08ef2d00466046c0bd]) (by decide+kernel)
def stopd8_58:=stops 40 [0x3bc9b4116e4da08bf29d045bf6045ef6045f8448c0477ac9822fc113497611240af0890440ef5c0881bf081103beadc117e22a08bb1150440fbbc08bdbc08bf,0xf70590bf137045f84b822fc2dc7f5816e5f820b72fc80c7f203585f901822fe11a2bc6422bd4422fe155e97f57708bf8408d1de321023bc155c97f0b815f0817,0x3ea3f821f52fd602387bbc5808]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 903 2746 [0xa4065709050214eac0dea0c81808c7015ab8480eb453cad4c27c10acbd1e8dc4569e1dcacd019b159f81fc066c3bc378256961dd6682a886124108272410514f,0x7a246ceb95afade09f50644c04658ad6d1c406b9a24648050e2b5309f456860accc1958b8ac3c9e923103e84648567e4fa8ef40877420ce4b8e21046d0218c40,0xb5315a72e804372e90d44ce2240256f90dd3bd2093b7f27eab0dea0905b51a2216fa880858419170fb7f95ad82b6715b180bf2b5720acdde958d842a8d39ca31,0x11402325e414ee08d308877c10460c95801dc4baad1df4e27c32d13d3e0143aab4101192754962044f843bc19e80c4f0066d1c6705edfeb9e0ef1fc06a21dc40,0x8f5070c8256ce2b6f3be38908f44e39d702b5f5bd4bd54704550520408bf193313d47743bc0adad498fe81ffd436b183504231dc50880a749829548fe021ba88,0xe0fa329e3d1de27d13924b194b1ea1df512042f451cf4115b98040c20040c85512c6207dd7109f1778159f84210ef109e821de386da31da35ea8528e245f8c9b,0x20ef1fc51f04808d0897eaa8ce15bf8adec84538ec01ff0fbe802370856ee0ff573c05a31003fe198b2b036ef1c40954811b99f1c76ef2fefd4407822140cbfb,0xf48b6c8c1c9462a3e6e390081c332656205dddaa8cf6f4e95b5884e9c1003b8566d63154770762007fc046e51c42b7480dc931f198f3bdbe55e684d008a159b4,0x245714a19973ba1d108812718c48d8802076baa735e1b8bc477259469b40ec0440103897ae21ba8903bc5539ec14a17040207020a9fc8f89b19e22a845bf9e08,0x88520119a32110ef8208c42ef8ccf93c235c2204102110ef8228c4082d0ccd9dc2b7f02809c0ae0c06d0edbe803e388040aded2e21b05b]) (by decide+kernel)
def stopd8_59:=stops 40 [0xda045f8788fe083c4bf3451fcd14117e6d208bf5ef045e937822f49bc117e6863f823432fcf8c7f3e3045f8ee822fc108d97a0846cbf5ed045e9f08fe7c208bf,0x7eaf23f84bac387b84be42fcd9c25cbf377045faf8822f4111c97f981177986023ec111b97ae8117e50208bd0570bf045ba5ebc0450f7c408bf1c5045eda045e,0x604b97e12e16e5fabd84b9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 734 1641 [0xc71138b0df2e81110549deef84e338bbddf09683781468420104088420441bc0bf8e08ef2c443be08630bf104104110c71df294629749df041bfd04221df051c,0x5df161bc140fe2b9eef885517b1c148444ba4ef83e82049d82044a3855525885f8d43631895885fa08c2ab10810915dd2046d04615585fd442553d41e084350d,0xd68e0b170abfc27bbeaa210886f24e70086b8883ed62bbe2d546710abdcef8aa8bdc12253f00fb39153c237c55ee42350a97c2e5ddf12a82570e1481e7823ee1,0xfb990ce9b5c239c082c37958187f41188ae2d1c104425c77c441df428484210886f24eb4716b8b9f6f07dbc577ea4b165bf9e157d9df1027953382310271849,0xf41188ae0d1c1046df1df1108c254b5443eee119db3b802d64088443a31c174221bc2b8f7a823259bfa08c48675cee2058a02702b8b01b0ae1c3fa28c25470c6,0x8040e1fc044360890c629718c550bf97a18c40a26ef12ad8044414eac370bf1025af1c44b07f1dc51c25534707dec0233c61708ef002a60ac1c08020715c9ad,0xbc912b7902093f80e184d80103aa227f420ae5c024ad6368081c22588f6096c4092b38da158c36810843a20081c3186d001038e310215cb87608ba0351dd0876,0x462a8cfafce03a615805d85c25732d70575103efe11b7b7bc1133989d]) (by decide+kernel)
def stopd8_60:=stops 40 [0x902dcbf2551ff22be97f92b04bf584165eac20b2fd655f97a3a23f891982fc609197e7048cb7782465b9b28feb0e0919ef9048cbf3671232fcd95617e12e60bf,0xff684f4bfad31feb447facf1fc7747d4bfacd1fc776b2cbfac91fc46eb1cbf11b1f52feb147f58a0bfccb0bbbcb0bfac3585bac2812dd616e96f90c13e33213f,0x1683c4bfad7b45fd6a8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 565 1759 [0x80558040e0237020160574604807fd1c2b9b08457529c2b9f15cdb9e8081dae807fde8bca7076ee8100bb92be212bb904e2b9c7e0c01762afe3ba93f8af8b8ac,0x1c20441be0954d8e71d375100346a823a24202ba77a8005ec47c72a8425b821da8848a304d8a5828d767f69d6311af051cf1dc442103b04810aa21d40b8e15cf,0x802070fc386e1c213612bd8230ae7c20054c0cf2baf2b40103b5c2310810e895a128e15d58addc2ee87702ba315cb84ac1d8040e49e03fe3d51c11095873c408,0x5687440b1088963c5ba7a054e7b2b830e88dc70da0962c3f2643736015fc568aecc4b0e158fc790dcb807de0a44b0635d0fc581b8b3bd448443a3f881b3d92bf,0x4b105682a811d10df1c408de204021bd0a109630a70c812106f2df28c421021081542fc110ef88463887410593f84b3625970900fcd897046e9d51ff2bb312f1,0x4620de49ce08cd710d42aff67f5f550a71c208c41bc10837824b5ec55b42a887608a11c0a7f107b0474408ec2305046]) (by decide+kernel)
def stopd8_61:=stops 40 [0x2dd4142fca11c96f98a17778a17e50b74b7ae1785be2304f8cc44fe20f12fc95c7fc55be5fe2add2ff156d97e38a60bf1838a5fbc1c52deb647fb460bf1968bf,0xb4bd5f71ffc2fa97fe0b04bf18f5f32f6bac63cbd5f31ff33c2eef3c2fee1a2bc65c2beba6e17e2d23f8b4dc2feb9ee17ef05a4bf78b165fd728ff5c63fa0894,0x14efc17be2b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 500 1770 [0x10815e18422bbf07a002f623c2a8425ba40571608c1371c1007ec3be22211c621fa30949c7d4844c8ea88aeec2e22b001ab15db9546718cd740b563f3e12d4b7,0xb58968c3f5611bcf54f715ee8422b030fea38e86f259f0807e9c378e551211002d6106f0415e5aa0a40808c5c2146bc712014b08016b084082bc70467ffa823b,0x425c312df843f6e11bdf13cbba151e08fb2768264720af0c82bbb27af455112d9844795db800df0243a225af0ec42900bd93d028e3b44b4e1faf21bd302f7400,0x57a6e74579e485511544cee25cb2002edae518882cc3f760091c37c60566d002d610e8c62421eea388746315a5511c609b18c4ad0463b4118281368100bc7520,0x5efa9d0ae2ba715410443a57b601725d30fe190df7807dea00b5915ef8af6c4b9e158fdf90df5807de0a8e2005ac15eba38cf10048ef719e6f39e0b432d08af6,0x11ec2c5c0dfb8e303fa820a015720af8d1c1108f67184ef61210218c482304486309ddc4fe218c4290c61]) (by decide+kernel)
def stopd8_62:=stops 40 [0xf6023ffe345f8cfc5ffe0932fff0e797f5fff8bfafd1febec7faf91fc784f7cbfaf71e12febd47faf31fd7dfc17be17d4bdaf1f05ef82c12f54f7c17be2bbcbd,0x597e32c24bf0f3205fe64172ec3cd05cbe1960e5d9bb9c2dce11c96f98e17778e17ee8d15e31d15ee9604bf08f1fc23dd17eeac14bfb03745f9409a2fc614097,0x30804bf0f30ad2fc658]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 553 2809 [0x5511a935fa828108cd71083d823a204760d448a30da08c37885510350dd4562044fe2a8e8a38a383511b914fe08453dc73f998e228cfee406a082bbf10a8128c,0x1d8208110834002f623c2a8425b8351084251c584c8ff324e8340881d7a8ad057e55519c6335d02d5e1323fccd4b7010de218c1178ed17a8e3ab208e898e29fc,0xae2c74a031611020a61267f61a638b5f9eb9ede22a053cc227f29018b05498243c21080153081a8c24c70414384c80fe722e121608c4204141002a610202e081,0x183810a05820178eaa89829111ea9801ee048745505277501311ae9849c2a57e526ba0917002a644b2b0938548fe526b84898616410844fe082820081c73c77,0xdd26ba16c1ce1722091f2f7a102072a6fc55040e5b08caa044bde21a9ae0b4ec05ec5ba881015efe7b77fe141fba48fa40848d95b83ff437e21006568e202d44,0x1310aa33802ce2dabe819c39d16fafef0a0f]) (by decide+kernel)
def stopd8_63:=stops 40 [0x9b97f9af17798894bbbc44a5ede2252fc658d97632c64bb1962e5f8cb152ff316997640b4cbf5f92d32f8658997e31654bb196225f8cb0f2fc658696e30804b7,0xb2e5de6205d8c1152ec605e97c302e4becc46e5d902372f4811b97e32c74bfbc4f65bde27b2fc40c77bc2065bde1032fc613d96e3040cb7182065fde0ad2fef0,0xcc15a5de62392ed0673177984dcbb18]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 440 2821 [0xc98c60802ce15abe216fafef058e8049e2d9451ef57edea37e0b4e80bd88f040a04057bc6dc10821988f408a38900eb836e7b2dc7112750df2dbff44c7667ef,0x3ff102e8a09456a382e987951a401df15922b04050ac94876050ac91ffa3d96c11ecb608017b0202096ea20396e3880a08049e2d8013e047fe85510265ba03a4,0x87dca17ba7b04cf0917094f62e4a119ce96f962a413edcf649c7102750df34cef9674ef9f5fde098840802ce158aa7bd05102e29d9a98ffc46b85121d485859a,0x35e20138f45b1003be04011d8a09e922df806562d82a8aea2a8a9a10ffd08231935519c01670acd7421d04d0c54a7a04d09e98a91d1402f64f428e3c6bd68504,0xc6cffd38cca35c424ac1be050b1e8b628e2291e9234f665a2ac19f0996ea2bffb28d74124e]) (by decide+kernel)
def stopd8_64:=stops 40 [0xfc494917e48af4bf18bb2f2f6cb462cbd196565d8cb292fc607e97e30ffcbe1964e5f5928fe15a4725b8c59b2fc659197e83226e5b8cb212ec658f97e30744bf,0x1f72fc6e6cc4b75fb1b92dd7ec7f205245e920d12f49c4917a4845cbd141245e922bb2f4494917a48af4bd205245f920d12fc9c4917e4845cbf141245f922bb2,0x19d505fa835f2fd40fe97ea1694bf5a3505fa8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 730 1821 [0x2586e16fcf65b0420aea162991ecb11c3188163b005ec47c711629876801eb16c1002f623e3954212dc231544219f5f9c178801dc20987cb5c15d440ff784bef,0x2c5f06718be990463147d0028e2c5f24058b6483f10b15d5031a87f88421080063c5b0400bd88f0aa1096e7b2c4f2a82319ae0960787fcc238fea96e7b2c4b0,0x8026c163b90036623f01a82c77df2c7306028e18c4209370c628f858e608c407e18028e09bdc4c96416378026c58d62c67215c400a381c870152e10163192b42,0x35fa0c4753d210aa6fe137da388742c7f00860b84d06009b04c561038f8e4bbe89044163f84297bab171201408a0d27a4187b93278722def80a38257de8163d,0x8e2c8f0029e05540e3e164781a8812c8b0907e21643801470290137fb3e132984113c44dfc042c8308efbe0883262f5410726df3c812762c8302059631933c05,0xee028e4f4080e5183bf108b2dc004d88fc2cb33380a38015b165783f7100d98b2ac028e43181a796558b29c08028e0b28c01362c9f164d8727c164b832c93002,0xb3fef8219007872dc59860b2bc592e4f0051c20ff4138028e1cb31bf965f843a8417e200b21caf57f6f04b2ec2597e009b204f2c930200b98dfcb2ec57e2a84f,0x1144b87fc4b7c733c82ccf03e8a409665b9cefc2cc70900ad8065d5158210574e84088755a1027ff0ff2cbb0027ef7072ec0306108270c051c6fe20b30c2165d,0xd2ceb01383825fdf104dffd40acb39c04e060734c166b802a6c8b38c59be0b36dce200cb80ff6388b35c00cb94ba41f8859a6a9e8c6554b81f81667bd56e908b,0x241675848ff1263308273d11cdf1673849e127e1]) (by decide+kernel)
def stopd8_65:=stops 7 [0xb351ffb2a197fd9504bfb331fd4102fd41a597ea0fe4bf]
set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 121 2498 [0x2841851131c4167f81068744dd44344c9396e9e1286289309f2cfb082cf77a16798459de041ab44f63f454ab1ff974844140abebd13cb3bc05133c6a6fe07fa2,0x10207080177023a2f04e78e9b0a1e41020b40c0]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0++stopd8_1)++(stopd8_2++stopd8_3))++((stopd8_4++stopd8_5)++(stopd8_6++stopd8_7)))++(((stopd8_8++stopd8_9)++(stopd8_10++stopd8_11))++((stopd8_12++stopd8_13)++(stopd8_14++stopd8_15))))++((((stopd8_16++stopd8_17)++(stopd8_18++stopd8_19))++((stopd8_20++stopd8_21)++(stopd8_22++stopd8_23)))++(((stopd8_24++stopd8_25)++(stopd8_26++stopd8_27))++((stopd8_28++stopd8_29)++(stopd8_30++(stopd8_31++stopd8_32))))))++(((((stopd8_33++stopd8_34)++(stopd8_35++stopd8_36))++((stopd8_37++stopd8_38)++(stopd8_39++stopd8_40)))++(((stopd8_41++stopd8_42)++(stopd8_43++stopd8_44))++((stopd8_45++stopd8_46)++(stopd8_47++stopd8_48))))++((((stopd8_49++stopd8_50)++(stopd8_51++stopd8_52))++((stopd8_53++stopd8_54)++(stopd8_55++stopd8_56)))++(((stopd8_57++stopd8_58)++(stopd8_59++stopd8_60))++((stopd8_61++stopd8_62)++(stopd8_63++(stopd8_64++stopd8_65)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 stopl8_3)) (LA (LA stopl8_4 stopl8_5) (LA stopl8_6 stopl8_7))) (LA (LA (LA stopl8_8 stopl8_9) (LA stopl8_10 stopl8_11)) (LA (LA stopl8_12 stopl8_13) (LA stopl8_14 stopl8_15)))) (LA (LA (LA (LA stopl8_16 stopl8_17) (LA stopl8_18 stopl8_19)) (LA (LA stopl8_20 stopl8_21) (LA stopl8_22 stopl8_23))) (LA (LA (LA stopl8_24 stopl8_25) (LA stopl8_26 stopl8_27)) (LA (LA stopl8_28 stopl8_29) (LA stopl8_30 (LA stopl8_31 stopl8_32)))))) (LA (LA (LA (LA (LA stopl8_33 stopl8_34) (LA stopl8_35 stopl8_36)) (LA (LA stopl8_37 stopl8_38) (LA stopl8_39 stopl8_40))) (LA (LA (LA stopl8_41 stopl8_42) (LA stopl8_43 stopl8_44)) (LA (LA stopl8_45 stopl8_46) (LA stopl8_47 stopl8_48)))) (LA (LA (LA (LA stopl8_49 stopl8_50) (LA stopl8_51 stopl8_52)) (LA (LA stopl8_53 stopl8_54) (LA stopl8_55 stopl8_56))) (LA (LA (LA stopl8_57 stopl8_58) (LA stopl8_59 stopl8_60)) (LA (LA stopl8_61 stopl8_62) (LA stopl8_63 (LA stopl8_64 stopl8_65)))))))
def stop_x_8:=toC256 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2607=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 280 280 2607 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2607) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x17e20d17e20c17ec0417e30417e20e17e17e20bf1050bf0a1105f88045e88045fce105fa2105e88085fa4105f96105f80105d72105f0628fe3663fb41fc28c7b,0x30e45f8ce45ff2385ff21792fc2ff917ef3917fc8a17fc84bcbf0a1e45face45fd9c8ff66e3f8db8ffc8117f3b917fc8217e93917fc8717e5b9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1228 283 [0xd5cb89942fb2ba1bebd0794e7903e39e7985111fa04d7a0fa2d40f28aa7b1d10af1215718fc0f8acf333cf30960504a07945737c13dba099e79e6233cc74a5b1,0x3f2bb5099e63182f328d4ed147939c4424b5259ee8b5599e79e6173cd19e798e94288ad6845487ed8e798c60ba1afcc42e79e6398ac61bd261e53988baf0f85c,0xbaf12d998dacd2d885cd16a2169d948fc11b456d96d9a73c42a4d39c57c2dd7cb28549a43cc16ef5f1fe6224539a04eca0ba8e858e3261a6a5ad0428290d27f2,0x526b32e7b44de6ab477de686f0cf9dcdd7cb1142c7fefa6505bbd7f7f9891fe608e8c710b277625d31c52d0280d440d768977e2676a10a974946305bb495c89d,0xf9a228a448eebe23d941051e4a118a98ddaa9b4128874c2da8a3f47b681731cddc1bb4d891409badccd1979e79bb9a5254de4a2518c1684de79330d1dcf3417b,0x83a6a63e682ecb6d340f39c54a6a27127b20e474a47faf88f650423f2c71149751db428874acd108082bbf47f6817dca3a3a639682eab4e7991bce2bd44ca4f7,0xf1a251f8844cd45b6451f8ac4ba61c9a11502c7de5b288c61269e68a1a2c68c1a50a4e7bdd354c945b2901a355b6db5108e8d4147bb44904910849a8df955192,0xd2fb413c350ae4149ce11f2852656d91bf1d05f7e2cea156a957246391f941751d56e7dcb66bc567525ab32973507bbe6fbe5b08ad1b4d0b1cbed12b128e4d05,0x25622d822c323e98a3871aa1a4ec9a7bc46ae5212da381b99b9da83d0883929c242445d657396fc741116a157198fc423f4051b5119359b5f349c5fe1b7df094,0x42966e0505947442144622d839aa88588bc62bca0aa7a9b2c4bae4e54f059b04296af0282ca3a210a23116c11768c466518ac55154965b05c6304a310840846,0x281427059461b3d8222596c7558aa2164e6ed94571d3da40a42d88cf4503c11d3d96c42e79e607945737c45510b136f186e13aa7498b5ccb12dbc9d934f059b,0xa4b197908c2756225d4b63a6ea08845b102283510a60b284e5186cf6088965b1d560504a311eed304a138e8843332084613ab112ea5b1d3750442044025116c1,0x141651d1086c8845b10d8cf279d49659a82de18ca496c12024163a21735108b64b39f5332d51cd7b71bf20649d9328c47be4c11d282210a]) (by decide+kernel)
def stopd9_1:=stops 40 [0xfe8182fd8502fc6502fe81c2fc2fe817f40a17e14340bf0540bd0540bf9d40bf4540bd0940bf4940bf2d40bf5540be1291fca0c7f0851fc31c7be468bfe460bf,0x17ea8bf78a8bf5450bf5425e5f850aa2fd62a2fd5022fe72a2fd5042fd22a2fd50e2fcb2a2fc02a2e86047f2d51fdc0eee07f1531de81a2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 1287 474 [0x92ac422d8703e25cf3cc0f28ae679e614df012dba099e79e6233cc74aad87c4a720d4119ae18cbc90923a08aa5b040a739069a6a017f464a48491d04552d8205,0x491825b112d3346ea59b5599e63182e85b2e6442e61fe65181d2cc15cac98aa7b1d15410b987f9ab108b61c0f8b3c116a07f3ca2a9ec74552da1cf9e545e72b4,0xe2c8b5ccb12d40ff5ca9e0b36b4cb8725b2956d438d4254d1214376895e8571401fe6811b282ea3a16a214d0892684eadc70cb4127693f8df48d1a841718c1cc,0x69d681e91a3bd8b4378c848fda06e078839939823a31c42c9cd8e2cd44555b8e1c6884102c1a241f88f9a8428946311b4e245387207e85abda2662f510b42828,0x6c14ed04a3b523a0829d8944c681730ff31054bcf3cddd93928256b2681ee4c88bd442ede2201fc27e98ee41a325239332c4b51cd9b7ca69e0b36c8c87e5b29c,0x6951a85d28f2488845b10f14941078e4b1c452581443a07f50414ef4a28340a8a3a0ee48ba6a5a73ce71de97ed27b50a281f8ea10edc94100fcaedc80bb32a99,0x206334483f12ab6a3f5227a240fc1094c508a0593fbd16cab933cd8e23681639af6e2b5abdb510878d414623449959129b6a37e2e0ebc726a6bda07e738f24c5,0x2877be441ef95e9a5fd276ae680bfa346822104f31a7396da875a5fa91bf1d0433108414387e31c7b24a0ba8eaf7b62e939d49629135e990b7865b17b42c706a,0xc1cf333cd19e62077530b6c73cf3cccf3097981e515cdf1553d882db04cf333ccf65b10fd04e22ed13b6a6b869ab5cb4429ad29cb8d120298025bf1d040a2108,0x8ebc69ed599e79e79e6679e61d6ad6db03e39e75193a8533d796a2bc2620bed3a511050f4ad839d3a38c2a104e179f5e25a81fcf2822a9ec779ed881473aba56,0xaee5b29a566f3ebe59435982dd84af224b251282ca3b1c32d12392d1b15a516cfe0e79e651a6da48b291a46923a7b38c5691c99e63182c9645a61a4cd273917c,0xd04ee9926891a4b68d03dbb477bf6d06971a6fd79264cb117d184ca0b7611b488e4944a0b28ec7103448acbb6cc6961a20e6aa2162ed1427b4c3cd25a669cf10,0xa13828682da34e79ce2bd669ec12823baf8223d94104ed0474f60ac43a506388a0899a096a092d5269ee3850284e0b48d5cd39e738ae23d889651d56aa2162e,0x8e22822a6825a824b561a7b08c44982ca13a96b56d4a7254911ec44b28eab]) (by decide+kernel)
def stopd9_2:=stops 40 [0xba5dce005d80445d80085d800cf2ed2002ec0582ec00e2ec0462ecb002ec00a2ec0202ec00aa97602b174003174a8d17ea8c17ec1517e31517ea8e17ea85e4bf,0x1a2ec0182ed8002ec6002ec01c2ec00bc97617e00bb7800bb0050bb0025e5d850802ed6002ec0602ec04a2ec0362ec01e2ec00419760021cbb0008bb001]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 1590 690 [0xdb6d35b449d24163a6bc134d1135436dc45b58d2a665b40a4b9cdb6d35b446fc9f53058d05ba694749ce4c1371a7b0436516be088f650415b411d3d82b10e941,0xdc4d39369c9ea474102885728275a276ad6fac5a574cd68af51b85a716f393a48e8205101e504a0b28e96cd7e7504c3444d50df7cb6258d2a64b5112e3b4579c,0x680fb1d36c73cc63059b0a5b292f28ae3a7b08cb7521c9133cc6310b3cf3ccf6e81f2db2e79d42850450b98944679a2ba510a84b67b287c450d5cd0d934af9aa,0x45cf596d9514cf34e89466b10b607c25b497ec9196ce4cf3cc2e61ca1404a4bca2bba515437cb607c4cf3cf33359e79a096b9b6d969285979730aae66aa7b1dd,0x166622eb28ae525e52923a7b296f3b4d7899e61735999e7984b35ea686f9612525e515ca09ec0f96dd04cf3cc2e61ca1182525e515fd94407cb6267992f28ae5,0x95d2e63b1a5570f9516caaf105a433ad61eda08a4bd5c74f7996c497e614733d94752b6559e628a6e44b35b34a8d02710b607d1b9a088094ae18d2f4c89516a2,0x88a44a8a3182c45cf592f32d96d2264b3e730aae3a7bccb64ec9af866442e79e7985cc2a2e68b9e751326d269c1ab1844c82bc9c915ce2981642e72f2e72ccfd,0x95bb4a67ecae97312824b2f0f9516ca6e2aa2160cfac2be6a4bca2b8e9eca5b115f33d94751516d99894b52443ad27b783423659c42d81f414d208ba952f1009,0x7945711a9a56c06e069b252444b28aa5d525b74b985cf30cf34504cdad1b4db65b95b99a43c92b2147252485aca46179206e68c92f45e6a47131cce7f32cb9ab,0x620bed3a5573ed7cda2da4de4d5e9a42c933253496d2624a3464a154b29df32acdbcf3cc4176af6ca6ea68bfada92848949794570496541f3ddb04cf3cea0949,0xa369b733512124d495d25dc99728e4928552ca824cd536ccd6614496b59e636fb424e4a792d24c494026669b6525e3a7b040aae8b6097345cc2e62ba2d49794b,0xa7edb2d38355d17124b29ad1090df56a5d4545020d4b7359c98928a4b6930e4d3938e50f99d66d94571d3d820597a2d825cd1497956db2d4572cd105f69d2cbd,0xbf60c70412668486b38b582c928a4bd5ca5b115d04979415d2b614f711a22525ab81d520b270b607d4b3d8afccf9214cc1292f3da0d394c26d1475a79ab1a52d,0xd7ad296d135b2f2024a39464c92ca6b482437d68974a6625e99568a50d84d529b99a7d6ab9ece390f2905d45d9cab88f49beca59a45d0928a4bc74a088a83e25,0x728222a0f896fd82088252f022a59f582e727b28ae52d88ae822b9404b6147d97325cbc083903e659c585b03ea59ec5b268b90a1497aa67b28aeaa0996a46a58,0x2852594c793664e693da50494724422d82472093094aebb4d4a5a5bfcd1e6a1266b168b96d46ab6d97919258c827ac881c82319e04897c9c7ca5d645d2b2e945,0xc972f256519f270c9dd27f4a192ce92485b03e84ae41271295d7e9a94f4f8f225725f499769c6a50d4547b1d2b96c1681730aa3367b6c36fb484924243024a69,0x5b04571235836e34cad44e493b262499d26bc9d327b4a0d28a4a59299c825025261a409ea69f264dca474f65040b2f0552d83504a7b28ea570b650b5da381a5c,0x4bc28d10b6a4d6dd6e66ef684a4a3624ea93de507945652d94d241283285879027a9e7cf9dd2474f65040aae0aa]) (by decide+kernel)
def stopd9_3:=stops 40 [0x416c17e2da3f9038fe18d17e18c17ec0317e30317e18e16ef0316e18a16eb0316e18117f38317e18217e90317e18716e58316e1663f8a48fe1ee3db21fc9cc7f,0x6d63f9758fe2be3d8708fe3c63f8829a2fc414c17ec0414bf1820a5fad58feb523f882822fc414374bf9c20a5f882a22fc414217e20a19e5fa41052fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1221 1044 [0x207cb503ca09ec4fc47ed21be065ab303e2b3cc63102233cd3becb625cf3a850a02ca2074572496503ca2b96cf7af133cc6305946478940f28ae23d86f96c744,0x61463e4df9799ecb6e99e79c718890f6217312c70a1f9494a3003dc8b9e7f9cb3ec9003dc07c2e6ae5c4ca7cf27f926fa4697303e39e7504a4b2854fea1be7f1,0xf10cecf07285a538c1bce2b82b83911e355f2d16a67e50415eca2c74a6ff293f92d166220cff310a02577ec1a8ec7113f8ca4a30d1058e266890213f1935099e,0x962d64d03e1347788efa49ad37a802c69622854ffd24d28fb28b74aefb99cfed34b98827e53d82ea3a66810869240b1c4ed1080d4159f8909a22233cf3050513,0x791ae942a2932ad0e3445836922eda27f8da828e9401b77b0a399ed32645a1868bb2835f26fb6689f96ef35d28e750a1404abbe942219f926889aee1bc6ba7be,0xbe0355b8a2d9443792315b5108bad10a02bec94626ad4de8d6fd142a20d144d5ed160dd4899fd46e96a0773006edec2a2fb2ac4c4f355b5d941b5937ccfe7b4b,0x15353f4f5b9f88d009b065b4004d870640b1c92d167e8b6d120149fa33b56f6f9680839093f33f74ed3f4c9b57b2a102d3a5f7a2d97ef928d1096b505274396f,0x84413fcfd1369768208456b476d2720357f8ed1f502389219f88bede742b8139ada736fd6809186fc757b1116a14048d9f8c713f3d82ea3b9f96cf79827f2fd1,0x9e622d8940f28aee96c133cfd8501281e515dd2d899f9a9916821188eb45520b73f21a21a29c716467367b501e85509cd8d5d1bf9a02266fc74f609413f28089,0x8e86e1098209146004faa53ca64b0dc2f385271da8896bd8a2dc721325d44215e3a8e309c76a092c6a7b2dd44210843a088e744a64b09fc11da96c15533cc467,0x6a665a0a9d14573d8d434c54e4e6c96576d8940f3d88809346c27e72595db6207947795dfa8827121394ca34406f37960a0a3a577c11c6138ed4b60c7108423d,0x9e67b56c3e39e799982503ca2bd4f626798940f28ae199ec4e4cd36a08aa5b1d041e99b6d41154b63aa385108420474b67b2e64b0c4cc344b63a210843a7b2d8,0x4b515d2a617d850a729c68141581f12d40f450bec2f3d7380e78c340a0ac0f8e799]) (by decide+kernel)
def stopd9_4:=stops 40 [0x97f3ab17e8ab17f58217f5833cbf4958bfb158bf4031fd6c47f0e31fc50c7f8068bf8060bf6100bf1900bf7900b75900b70500bf9d00bf0900bf4900bf1d00b7,0x26670bf0bf1332fc4cca17e26608bf9c2665f899842fcb09997e267a8be18d1fd0147f16f1ece547f5b31feb1a2feb182fd8562fc6562feb022feb06e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1184 1245 [0x9e6bbea1ac9ac1a5cc43d8e84622d44225e6da0a18c13d8ed442b9c6895abda2d68141414f98543a095410976984e1638039ea8ae03160c35099e7eca671c744,0x1635b35bf4bd9459f50d30a7d4c0aac0f38d56d769cae9ec1a849d3ae74055651a00e79535d0a8acf4aa09c981be58281fc073ded38e95004984934461a3bc97,0x400e78a22146986885752d18b5db4048c3a7b1140123080f288808e96cf79d49600e78ab4b75116a210ae95a2d6b76808390874f65b2dca51b1c3cd02885748d,0xa7b1083d328236c1cf318c162331d23a9b6503ca2b8e9ecb626798c622d822a107854542574576801570859e79e751d2d861a215d4b462d76d01130e9ec23154,0x5e0b27f92a4b515c76a1068a16a26850284e2bc248938c178874a08aa21428a054ada112d4572734c74016f084045a5046d8286305d04a21272da2d40fe79476,0x5273d82129488e96ca305e0a9a21d282662b30b509c5849b34994e738af525a56abc284e5102c768475a2cd5e2092a4112d13405d4f608222d8e81413d8351d1,0x20451ce4fd3272ed962770df2d49a681e79a3bea266cb64d66d10cc4834a0bb056d2e66e12ac846088740a09ec1a8e86f50594f2ac96a078ed4158d050986f98,0xfce797a4cfd5359345504a203ca3b506a3a5b3d97325fa68009b67cb6094f2d496a21d13f4ad5ad10e9ecb64da32c39fde096ce796a50b40a3a37e95ab5aaa24,0x6f88ae8250b98510566155c74a5b15510b27742cb281e5b15c74f7af15510b027009f140f2d8ae3b53d96ca228e2cf94f2fc89fab6b368aa09442b94749b5025,0x21d3d956a01a82504271da79680f042b81fb79e60d412e6084e3b4e801dc4f2c3e22a8ae5b05023cf74552d9ed20835179e80f828a350a973938bc74a0796cf6,0x8552d8233d54e78eec98efb4f1304120d0de4bc30d37a802c6142a86c051e697310a3b5116ea22d444b84c4897946d45510ae55a1769a6d4420552d82863116a,0x162c4c0fa803763d986833c111eca08462292c588b622d443b4981e23d9668460fa67b15cbb419e210]) (by decide+kernel)
def stopd9_5:=stops 40 [0x2fc3045e4bf0bf0c12fc305e17e4ea3b8648ee1923f860822fc304374bf9c1825f860a22fc5c47f5b91fc304717e18318bf0c12c5f8608a2fc4ccc17e304ccbf,0xc296317e58294bf1414a5f87585297c3ce3f9168fe4563f8748fe703ecbf0bf0fb2fc107d97f383ecbf2c1f65f9428fe6da3f9048f6b7e3f9f68fe29e3f8609c,0xb014a5f8528e2f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1077 1354 [0xbf8569c0ab0dfc568c28567c7b1d10acd8565c08ac984082b1e17ff15631c42abe03d0ae508c678202b16108552d822b821388104556c22dd40f1bf42b96a2,0x5d301e2b8e9ecb6207f8ae7851ec115cb08571c08ae1843a00b981562a8810a715bf2a802fe15bb5442b6e0456cc20401a30958840456bc8231002ee015ab046,0x84c90b078582c338af581106e2c0e112c16035fe2562b96c3880aff857ec02bee15f30af7857ac096c579c0af183d0aef8576caeaa7b1d576c500b760aebaa21,0x591c2c8615df0b1f9de2a802fe9756907c58ec6e082c6e163308858bd52d88560880f2d8b158589c00bf8588c3a2c3e0026c2c36161706e02bde04558881e85,0xcae2cde166b3b6c16670b3181165f01e80592c2c2e76ae2b7615a712c596cedb03c595c32e222ca60de2c9e164b17e083382bee15f30aeb8968572c2b36409ba,0xa382cc6005fc2d1e168b0b438115fb04653a16832119cf6088017f0b3f84082cf6100b5855a100ba2ca616370b0f8583caf6fd82cee167302c9e16330b0d8582,0x5cf0adf856bc2b4615ed94e2d464ce02fe16670e80c78445c15ff02c41159f20403dcac169f470054c4b169b20f802fe00f70209ec422169754b63a2b2d80b49,0xae3a2d962d8a016816c70208b6180f15c74f7af1100b142d7e03c104f602d7615c744116a321683216b723d8ba2d66050b2b816130aef85abc0b558658b5381,0x2c2258032616cb004f811707210b8191ed0a16ff02d7e16fb02dee6710e8b798415c3e082dde10b7580f40b7385b8c2bc7258b6f8df1d016db0b6b902da616cf,0x710ee2962059b17fe5b172308b7f842dce0de4bc5b4c5f8b6385aec2d7e171f0b8d85c5c22e2605d476a2170f541045b8c5392f16cf028063885bcc5380bb85c,0xba3817430b9f8053c2e7617370b999596c5082050213a00a98064c21d2d8b838a710b77aa205b6c01ee3d80b978108c42e5625880b93843a00c985b5c12e2286,0x2d510b4eed88bc385e0c2efe177b01e07c8fc74f680cac16c4177702ee6176f0bb581767470417630baf803c5d6c2eae196029e0f8aa7b1d0405d4c2e9e174b0,0x217c30bdf82717bb02f6eb607ea2bd4553d8ed3a017630bd985ebc90bd5ad820bd385e8c6f831c179f53bb13fe7179b16c5e5c0781f13f37c962f26745e3c85e,0x2fde1118c117eb5445b179b1ec5dfc2e6656817e70bf185f7c2fb629c17d7738ae217b71bf89588b62fa600e20d4117cf02138ed3cb42ba03ea07ed8be585f1c,0x630410405cec222d81f0533c5fec217bb07f8e9ec5fdc539ce00b98b602fe656ea28c173754407d54b60]) (by decide+kernel)
def stopd9_6:=stops 40 [0x2fc6ec7f3711fc4747b5c51fd70c7f0a5305f8c0a52fc294e17e14a2f25f85f85297ef0294bf0a5285fac0a52fc294117e14a1ba5fce0a52fd105297e14a10bf,0x8f8fe1ca10bf0e50cf2fc395217e1cb60bf0e51c5f872c62fc394b17e1ca28bf0eb345f8c0eb2fc3ace17e1d650bf0a10eb2fc3ac117e1d610bf481d65f960eb,0x395617e13e3e84f8fe23e3e8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1106 1487 [0xc0b8dc23158207ea5b0181302301e180b06e4b12d81f11807540f2d88258e73c370600dcf515cb6217bf01e25605116c5ffc4b0e2040bc1a5e620a40aa07c57a,0xd80b1767092c608c902a81f100df47040f96c1108553d8eab4cf1204318827e78bfd958bef845f3c3bc5f0c07885e7c1bc17874bcc50214eac05d8c303e181b0,0xf602c5dbc896308e11ec610c201ee28c5607ea5b0183f0e8c1d860dc306625896c0f88c17aa7b2da8e0bb5860ac2bc729c47b116c609c3aad0ae2fc6017a30a3,0x5510b027009f5b03c614c2b8ed4f65b184f0c710be580f05e3c2eee19e4b184b0aa2a81f2d88115c1a9ce07cb64e85f1c21bfa81e5b42f1617730bf3805e9c28,0xc499470623c031162717a76d9ec621c2b9be218833a08c3f861ec30ee430e6186f02861ad2f18670c31874617c5b15510b2774185b4b2d81e30ae15c74f7af1,0xb39c01770c5d844b005bc30be009f0316e43166a8862bc31560104629c84628c0c4f89c779d005d89e587d5457e7db1541e774552d9ec0614c0c4d8625c80f82,0x31ae09ea20418a3210c458495c418672be5a18d302319e102c3621002164230a610c658631c220630c0ba8ed445b10c5faa210c4f85510ae30c6050c60ba94e2,0x1ce04630588b6218e35443a315615c016f0c37825d218d70ee02f9e04629c3bc623c1bc186b4bc616c309e96231bef49c633dae0b372f10c6d8372dec92209f4,0x6225e30f6a8dfa05bacf51ca7003dc73802a61893030ee42e8c77827016f0842154b60823a02de51ce7801be062bdce2bd401b7030e61140c758271d42005bc3,0x70fb1d10c81863fc2018fb08960c7b85bf873c156208bd386316e15ea225e30fea802261d04063cc210aa5b04167bc9796c633c22d7a7b70443166116ea2b84,0x864dc07846089000b9864cc3ec4325e192b470649c21d0ffa820ac411544087b19230c8f8a310c8daa08203f2d5b48116c4322e47b19130c878642c0ad07ff19,0x41f12bc40cbd865dc232e6a8865bd52d92c56092f2d88570066c32d6196713f8cb18657c32b604655c08ca98653c32960442315888ca38650c327ea8864ed510,0x76c466ec336e19b30cd7819ab0cd38668c333e52fb6286305bb0661c3296192b0c858978ccd8571d3da9785b10665c3326198f0cc58661d525c70660c08cbf81,0x9f312f19ef0cf58679c33c619df0ced8675c33a6b68673c3396108663c331619730ca98653c327e192f0c8f8643c31fe2d81e338e0670cae0cbf866fcaa7b1d5,0x3d88681d5102340603c19f30cd79580ba0cff867ec33ee1]) (by decide+kernel)
def stopd9_7:=stops 40 [0x8b98fe6e63f8a28fe508d4bf0a12352fc211a97e908d4bf2c46a5fd9d8fe8163f9178f6baa3fae98fe80e3f96b8ee1f23b87c8fe1ca50bf0e512f2fc394284bf,0x1438b7d468bf19a8bfd470bf79a8bfd450bfd425e5f850ea2fd66a2ff5022fd16a2ff5042ff506797e93517f63517fa8717faa317e5b517e2b517e3d23f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1069 1666 [0x6e6edb09374c128ae24bc29d935dc16c5692caedb04b0994699682e3b63850037c7b259507c401be483d8874cc355d445a96c74108b6053d9455320d2cd11410,0xcd4bf31d296c50c60b48a092f28ae3a7bd788863058cbca2b827b25e51d104423d8ea2d88983505679709bcf35b2fb72f52d60d6ad7adb7eccc97a86af6b46bc,0xc45b42bda672645a10681414505d476a22d41051327f15e530423116a21d3dca68108c4211ec7465e90b134159d0ef38cbc3e08504a2b892f0a72c72594df1d0,0x56c518c16eed940f802b628ae3a7b2d885cccc6304961f87ccc15f3154f63a09987e5cd596c638cf10e96c79ee9d456980498f60504630445a823a2a9ee9338,0xd0052cad22fb9e79a0f0a13d4184cffeac45b28071cd9e914cc293979cb6c3f515f9e81154f63a2220a3514479ed8250b9a2e7f9bb2ab61f33f28ae6f92cae94,0x2d0a13e6078afa92c115d58222d943882172d4459a00b9874f6502825b02ab769c0052d5259ce00d18a0509d596c0a1c410c600a5aa538013e39c01771445b32,0x61c4f88245d70b509d5a55102216a15d5b4125c06abc284e5154014b0ad09bb459abc4118ac9782081fa96c0a094014b1442bc56081f2d445b34d15d2349fc17,0x20a98bfa64daacfb54bd9490533477b1686f1cb65c46c569b894274e988a35c052deab428a4b03e09f637a8898b30a4e4bc10103e5b144d2ff560c1688b607c9,0x9e0b39c571e344202e534037c14271d2596a14037c029628c5607ea5b028ed4452582081f288b600a5a3915a1427cc0f0037d504e715c47b116ca3aac598cba4,0xd5529c1673802a61fb44202e6b403dcaca1392ca83e200f7087501f014b4710a600a58a138081f2d894e00b5842154f63aac41427014b0fe2e7938029654d553,0x667b7414c8350ba5ad6cd15dfb4a792d9ad1d0052c4b28aa2a81f2d8200a58749796ccb4497af4eb5a07c16cd10dfd4572dbf68a4b66b4a5263e9878b802965a,0x19e7af0b2ea]) (by decide+kernel)
def stopd9_8:=stops 40 [0xfd80a2fc60a2fc51c2dde0a2dc5142dd60a2dc5022f45022fe70a2fd10a2f45042fd20a2fcb0a2df60fe2b617e7e628bf3751fc2647f141325f9188a2fd0347f,0x1d18b714d1fc49c7f2c68bf2c60bf6058bf1858bf1831fc77c7f2c08bf2c1ba5fce2c5f96445f96085f960cf2fd2162fcb582fc51a2fc5182]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1507 1798 [0x40f28aa08e8057e121571ffe856ca2b34544c284b2827ff37c04b537fa72f39ecaeebcffe21bfe68abd87ff0a12ca33a02bf07ff37c4273ca144a078057e37c4,0x1ffca7b045102b30084b405be0dfc104df0442177fcd0816fb315dd3debcb6267cf2d42c71d00afc8cf9e511ffd023af9cde7a48e79db59ffe80c03015fa5a2d,0xfcc5d378ad4dd6d3e677f5025d194060380b7d2c2e6ae536d286f740b7daf41e5dfc2db2895151328898237f34d44d37e5a285fffe9a694f65775e01598a6fe2,0xccdaf9625a9bfd3941057b28b1d2f3ebc060d9886ff9885012bbf60d4742d412139ffd319c287ffa802e6d7884cf3cccc230bec42efe58e1411402df029d337,0x976947d945ba577af013f6621ffca7b05d47566b5e8040acc0841437fa82087f82210bbfe750a140595debc0acc09bfbf6805363d899e79a282065a539ce7ff0,0xd0de0de6d0082de5a0856cefec1cc2922060580acd50058c39e614de57702b3173cc4a39d4285012a04bb5134d0d771534dee1a6ff3da3bc020b6be5a285fffe,0x76ae68d1a8539b71b8db99a7a6a11752a448c84fff0307c235006dc14773f615667b37c74cc351354b45edffe15145ea3b6a2b9edd28e750a140de504a6d1bed,0xdfdb942a26d48d4d5aedb21a234b5746fe690d244c8830a77f66262a90308c235006ece973f6144a2547267dbbfb06b66c36bb29be837340f3dba5455899d6a,0x4a2b302732040d355b478d47ff92d33412b3efaad402f62e375369fa36dcffe40491122812b3e72c402531252809ccaf8624d389ffc5ce072fbc0c2701398421,0x506a3a8a7b59d496325a89d9cfdd6804d873a92f7f080922a507f93739f0183004984a070dfe5fbee06158060c21080107062ffe6ff69906946996af654205a7,0x3fff1075a89a0cf6975a21472b1b5009f8488924a50ae4dcfff10ff28e57f013f2be215cfffd7f030bc22104e0091bd009cc3abd8809f83352ccc407dfd2a83,0x2c186e56108605bb542a37f0bb4e34108c4a9aeda4c68750a59595a2dcdf8d121a4400b98a590436669fdc0c3300c184209c01130604e61d5ec4060c0552ccc1,0xac15ca200ccc215f52581876562bd443a53d803a610ad0805d444b4529c05dc53d955853e68672a00b3c050280bb8062daeb9c05dc801736d68b460a27a92c06,0x60a37a89df0c432b084702dfa5aa802eeb78807d4022766efd4422ba8540351005a604a050de20ff495881a82187e4218c17529c029b12c3785e70a02ee29eca,0x36845b259bc4fb0c632b2d40f453d849f3d627ce51a02ee1d10059e259ec819a86c01772e7422d92cdde7d862f95d381f98ef2bbe0126a88b7d3a0020b7f6894,0x49456525820083b7a90c6b0851dade0b8e0282267b288a01298829258ac11bfde24319c2146ed705c3025a8ae8533d8499a7098539568e8802d312cf64148c62,0x63dbd8802e62364270044dc1c863980a436b82e78b53d94600bb8491343fc8d909c0123707218de028fc2e0b962d4f607814115a102050ccf65cc1005dc1fe43,0x33cc145a850a02577d945251045a8aee9a288a7511445407a3d882c853cdb222a2d804d80c7f7b12e7503ca17d9410285710068c7b0ff9e788034617396ca0]) (by decide+kernel)
def stopd9_9:=stops 40 [0x33cbf4838bfb038bf08b1fc22c717ebbe38bf0931fc3547f0d51c5faee8e2fc4f47f8c68bf8c60bf6118bf1918bf7918b75918b70518bf9d18bf0918bf4918bf,0x2c09597f67b60bf2251fec042bec042fca1c7fb050e5fa1ad82fc71a2fc7182fd80e2fc60e2fc10e2f410e2fc706e97f38717e88717a88717e10717e38]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 1462 1869 [0xc7e2c3f764012611f6f01e3ea61deef805661d7f0fdb84f63f6618c1d9302251c47b1f830460ba68a71faf0fd581fa703f4604aa0808fb984140068c2018b084,0x3fb628c420c972b4078fab87f5c3bed0fe9847f3c7b06a0fdfa9d7388fc187f2c5188419265687ddc00d187f1c3bed03f8643f7e35e95410df2c140fe0346f69,0x7e5c3fe603d410c9f018ff7844b1f630034637f0041c0807f3c7b1feb00ff387e4c203864d8b71f5b00ff1896013986fc1087f7c87f3c0d41fc30538fd387e2c,0x7c194e033ff8022609c805c7b08c5510034620130287eac3f360ca31e8fb385737f0048c1390078f604016101c4079003814040061fff1ec7fec3fee04400d18,0x5780d6c2116c129d101b83fc080cc11939a6f8035603fd101785c202b54401ad837c67820820271011b9e403e5ce02e6763f0604806c07806b637c02cf3a287e,0x64205fe20570ae6f805a676a3acf440a6a81fcf204f027b005cc2e806b6204b1023b9e40864407ee7203b00b987e1d39baf8847b52fb379eb9c05cd384dfb206,0x96602ff0845b0417440f6005cc0903b881cc7b00a6c51935a6f95f8200b991037a9cdf3d80536081ac7f805fe1d108420819c240c614044e3fc817c40b6763f1,0x8e305e21ecb041463fc827c3189017f92209b104b815c824c409e15411d00bfc08411e208b10438ff2083103f87e3d35baf8847b259d5a7faa12ee4cdf37e481,0x20bb105b8405dfb05d4751059b5c82bc803330829ff2325803560cb72b207f21338902d9dfb04747640761296806ac200c585510233c82ac00b98829c1fe0199,0xce3a419e47b20cb20403561590418a7440be76407e1402e6575cf2d01998457c5515e4b5ef9d00b995c5ba3b420831c201608830c1fe02e63d905f958f5780ff,0x60ff20db10578d78041620f71079820ef00b98029b10758e305e3de60839c41c667906fb5d106daa00b9810884d192c0333065d8291c0dc6120d7543fe9c834d,0x754f2d57e208aa20421231fe423e18c1608041620ff107d8846c422e21131087aa7b110859a325805360cbf2b0ff0204302201f085e420e210354105c83fc41f,0x77c4550dc961bd021e2044e76908e3043fc84ac00b985e014d87b7c002e621271ec1609da7afc0082c7f82e08026d9192cafc330cad7b04744410e04ff1143b6,0x5993c82ac026f531a284d188020b0663958525801b9c3bcb21375401735bc834c9ee909991ec84bc8157e2b208f10459021e8089c8811c84ef44046772c020b2,0x851c6f0082c8850c427e120771039881ac7f9025880cc405620270056698d0187540163237883fd909d9dc5ea2176f760416afc47f841fe20fb041be0831c10,0xa2167338bd774402734b6fbc094caf8aa83ef6ff5c858c7f90af8630de010591d1a7fa9f2edcbb93748df72066584029b107f883ec42b6215710a98853c4296,0x983fc420588217710b98094c02242be211f10698085bca58fc9854b6fbc094c539ce2e908ac85ad36cdf5206718094c05278f7904f8a720630802e6204f738a1,0x1eebf1218b10c38860c4b3fc838c02e654e3f2e009b4a6e7c85fc2b1d049b26f990339c80a535bfdc85ec0ba8e8802e637f94dcfd7e012615507dc041d6f100b,0x6c2a4b444e7535cdf120675abf0295c2e1fe8017309bfc96aff5fabe2aa13afe0246170094c082ebfa8433e44336219708563a10c984ff55005cd506a3a2218f,0xc2a434440466a9bde40cef00d580a5b1ee4146d71206708fff21b9f01ab33c55427f701136b8129810580d5aa221a708563a10d1900b980173084839c416e07e,0x1876a7bd796c44437e13e99eae2081154ae028086ec6f90db886cd4e435e5ce02e60963a435603c035b026f827b74118c96027b043a0a0ff1410b18848c207e7,0x7188035f0203c1410e38870c01af823100586109f0448a700b0c010]) (by decide+kernel)
def stopd9_10:=stops 40 [0x8588ee13a3b84e8fe90117e90374bf9c90bf4888bfb060bf1960bfb070bfb02f25f85fd82fde582fec142fd6582fec022f6c022fe7582fd1582f52582bc4ac7f,0x1794bf0db085f845e32fce06797e19e2f25f85f86797ef033cbf0419e5fce0cf2fc206795e3ca3f9bc8fe2ee3d8408fe90c15e90e17e905e4bf0bf485fa4785f,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 1131 2162 [0x30a0890cf035f02078067eb4c571100b7608019b05571330404c10329a90b2f2cc4c4d221dfab4a033dc0586960109877803be154f63a01618d788287882db11,0x421da9ec96ad4703c0243136956af72d2c8877ec922067d80d7d50058c23bca140d7c25cf318e626877d1694f0981e0121bd30de4b143bc13bd78e626601af86,0x3bea81e4b15c4070d0b16e37e0804f6c14a54faf88f65042319e0510e94966c1141012d4f60a08c679eea3a0525ab408b34106781413d806b60423112ca003b8,0xbc6a256f110280336409141651d88ce80cfc0b434778502dfe2293f8afaf0a8415cd36a27c10d0f1e8024609d9e19820780426e7960aa0718c28af50732cd100,0x9c50012185796a7cbabd2291ba8e245f868989c212c0bae96201f50083d9bbcb527f9723253c1ffd41282ca3b18c2d44527f0411004460066c507327f2e60e63,0xb05318213c0dde05db7b331d3d4cb34d3431a4a0e74cb1350349cae14be06eb3a660940f4089936bb5730a4fe927f00b3c6fba83ccc019b12e50df997f51ff89,0xa00cd805ac0cf3faf62a8289fc2823a3bcd0ce807adae2a7016b1912b4c9372050410843a797222c6108125803d60d2f2b84f932ed36d742610996a6809570d2,0xae7015313faeb3af80859007b8041167069990b016b058e14402a6403160453f96a210213f9ec009b0e88e78ecb5100336005ac0945702c73130062c5cc11470,0x642a5a48c9a9287cae9222116c97ec4822de570d3b042b8178c0227c92935651095d64f664116b01a6e0853082ef95c0066c2050066c99e7f048b474063c026b,0x98845407a027651a9422108b71c495c351c0851140f4662bc7259ecdf1d33cccc5725251292d8d4019b0a26b934547b174a5b2ab966976a26a54d01df150044,0x63d946ab971119c12a66588ef05bbd7bff978981eeff4c3788ab75e01afb1b4a2504a3b08c960dc6ea6225e4da20110519e60b76ae27eeb4a225454547b174a2,0x18540fce15ca74132c57a670101156082d1a994e02a624da88b375f3d814108c47b2cd05621d2831c450404b504962a9eca3638ce205c715265388811d02802d,0x4408504231e9c7e55e0acd47330b509d5a1114550a398ae4ba88352c10b614504a198ac52157a013145]) (by decide+kernel)
def stopd9_11:=stops 40 [0xbf0850bf5810bf0410bd0410bf081ba5fce085fa2085ea2085fae1fd7042fc20da97e29610bf203f84205f8ae8fe2ba10bf0827e5f8ed842fc209e97e14e10bf,0x1206f903fa29057a2905f85a8de16a88af0b5445f8968fe884b4bf2db445ffc1efe222ec2182bc2182fd8042bc6042fc21c2fc20bc97e17e10bf7810]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 1379 2287 [0x2c74f60980346034d551ae9117b06af811d2803560d8acec9cc962bcf6b3678844291fd4406a780bcc539e204a73805e60aaf968b9f3ca20586c418fca738af1,0x95d9fff9d4c9281e015f8137c962bba099922b82835acad5e4b04c7401831ec362b40d8488bf8359c094f600e98166daa4ce64b15e3a8162b88ca915e4b0d630,0x98077c14de085f0379817cc05ae84f9e042628aa7b1de72d94077c0446cc3eb315bcc539686b780a6b2782f7b30bf36d4ed28ae5cc2cb0aaf13e8ccdf06399d3,0xaf613d02fb8a27c15b4272e7992c57803be5513f515c033f0b382d15e4b0d7720c0b5c27e9304ad0427e9d0041e128270ca71646319e7dc523bff29e7118306b,0x623c2475240b5c850ae4b2c7f378497f8a498118706c180b5c91516c44a14e60863037b817ed98af9c7697f8067e0435fc2bd12c304c8b44f97fab6b96a90d41,0xcfc84f8326a59217308cd1427ccc45fe7c48802431a9a15ca538067e2ebe5a74c4f966f3c16ef5f7f91925102a7ca00ef8e34020314bfc4f92c553d8e88b982,0x908de7365a77889f41eae9e041e4f188033f094d285738dcea0121aa215e01b1652d5c400ef88b44f8810427c02433a709950ae512a451936445fe292e406c38,0xec90090cb5c408a4d901b1e0243053b8219c0df605ff4b66d45a8ae5b7e6291ca0243003b81484f579448b4934d36a07a268041e25b76d437d3a6328090c5f82,0xd09f982712904527c08c58364c2019f8bb4c34a15de50a0486cf33ed13e9da01af8d0978d4da42434a6d0163277883d5ca84fb3c42b93f4c05de8cf91083c829,0xc9606dd9588f6198e803d60d8ad03eb2088c9836dc0b8ad3d8ae3a006f82929b2da4b15e3a200afc7b402fac9426366b4463c4b15e06d9958842a9ec74570d8a,0x1bf04102488cd8371c0baad3d8031e1d003dc515c0a4b15e5029ed540dc30841b09c29992c57940a27d17304115e4b0dbf02513e551c28ae0bed29a488465c2b,0x62b4962bc01df08020309f4525892c9034829460467c1b9e0a7b043581bfc0c0e2a7c57c8dded427c0a2b9428b6934962bd06e589f5c180cc1a225d40f0077c2,0x518c16ef5e0c9a924973cf325e20934903c8294e0468c1bae0a7f043781c0c0c1e7ad42be66f16892c02033e6a7d4715d06e981740c1668d13e20048c1385223,0xe0ff28ae6f827b74125c587fc3685cf39750df24d38c17d4029b12cf6238c17529c029b54961bc2f3e63a4b3d906ab0b985cf3449cbddb4d894ba5b292d8965e,0x7600cda5b53d928040634ed3e4c573add78d43aa4019b15024511440b1d88ce80cfc11da29d48ef4040602dff09da62bebc34d4214cd0a67fcb69d1212d3a05f,0x2058ee3941a94292929dfe41a538040644dd7cb585a27f83502ddad7a4019f8e797f88142a34d02932e6488a724066c0295e12af01bc65710066c8b51145dfe5,0x921c6ca0580d7f8296610379c04069605ae13e00ef8962a9ec740203090ab8dfe856ca285a7627d4692946986804064cd258854f9416ef5f49a2be262144f944,0x50ab934aecbc32956122296e12b301bd6115c5a9f2e798101b5fd1a81ce62513e5cf305930d8d41f7222a3290d4]) (by decide+kernel)
def stopd9_12:=stops 40 [0x4011fd0547f13b1fc34c770d71dc35c7f9c50bf9c25e5fce0a12fe72c2fd11a2fc6222fd11c2fde222fd1142fd109797e14288bf5888bf9c889f44089f4408bf,0x843fc2045f82e05f844822fc1102fc2347f08d045f82e85f855822fc104997fa0117e085d4bfa408bf0441a5f940dd2fc4bc374bf0a10dd2fd606e97e083749f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 1731 2326 [0xc09a4c1e3504424c31af32d04d1e268b134389a0c0b77af97884cfe267b02d0ee5c492fc6c493198987c13039de4bc60de12cd825f2c99dc857ffa5d705dcbc4,0xea07935582ffd7c19c9a9c088379351844b098fc2bfc57b412d5839e4d3e2ff269b01e0ba9cf6f650f9258053e098edce2b8351d0269712cf64b4e562a82ddcb,0x592f25b72b113638bfea73dbc90de1323b9c5707d24f64b66049b0c078ef5f026bf08f64d7606a219c43bc2643009ec96bc0a26b701e22f026b312c09abc5fe6,0x9f54a76ea49784ce6e70986c02a625eb1ec9792dd811d936b8bff5f026d3027b00bfc0d40f26c702c9b3c5ff505bb925936589784cdea70985c02d610876a7b2,0x36f99c9b6c067c826e66de5e4cf6d7264b131190ae4c06670077c209d50ae4048cb4897bc3fd3be7212df8967c284203c7129786fd808730309842b74dfeba26,0x12e18968caa252f0dff010ee06170841938089b5c476092f026ef137594b4016b8925d7f82a81e397f87d38208a05b3bb44dce26e34bc99ec1e84b9e2098cb11,0x2703089bfccf0de226fb0353d889bdd503c74029f09b69049bcc2b1d11ab12c421c1e56859e4cfe0f57fa33a75d371232f267f093278989d7fa097cc3fd3be52,0x1c1ce84e2626ff024e2e15c49783bf8d14aa55c925805a637c5d0271306f136b2006f8046bc1c26059387aa079ec09c2c08907b1d1de3b049c1d503c741080f0,0x92c1046cd2f0e1f043f8188c49ce7adf4d27665f89cea53c6cf7721c360a87043d81c2c0c3ef6139189c7c049c67cdf6d27a52a9271b06293c7481c2e9785418,0xe11108f63aa5e20502285710cc9e7422108b71c4a5e1c4e04272b024e4e15c54bca7eed8e4b3d9be3a08847b1d25e48ee3cb4401df0a0088c84cd96d2404422d,0xc0c13a98c0e437108caa1e793958401263d813a78138c563a04e960423049d1d53d82b19cf11ec7409d0c4b56804414139f89cec4e6e273302ddcbc9a4c4e5,0x4f1604278713c18277f13bd89dddeabaa3709d8c4ebe19710303007e4a061de5a277313b789dad6f27672782cd818183f276313af8203c1016275b0ef275706f,0xecc4f5e2593d587793d3837cdd337c9b824f460279f1c61283893ac4e4d498f2ada690e084e187793cd827971bc9e4c4f1e03c01635c13a7487158222c110614,0x26704fbe37a802c69613ed89f5c4fa627cf7a4f9627c702cd8bbf27b313d783719708c4844a16b789332634b4b21b893e182744f7e4827bb2793dbbd5600d989,0x500ea8efb794018025713ff8022713fd89fdc4fe615437372dd9bc9fbde93f586305828015b128787744573c4481c5e026700b1813ec00ad89f9c3bc9f8c1bc0,0xeef49710089c08ff025135bc95904a2468646c64a3109db8470c0113838fd51dc42823140f8a06d6f281727449ffc14098de501e1fc1afd0ac4f393d24a02dae,0xfa703d3b91de506e283314179df0093021612f4e01e015989662c9972efaa94f2e26e4b0e433be111e06470b1050561fca09c22004ae281314079df0409edc4e,0x2108446824ded84c716b884411c707239df0893032585850a6284f5be9d14258a11cef8049809eec9e4efe277b0b556556928430ef044507e283b12c370089c6,0x9650d642778fe50ce0089c4ffe7604ae77d2103d0159863880257072595d4771083752dd94318285f050b6f4a15c3f94258a11c2e93ff80404fc6f159b678224,0xef288f094458a21c51061404aedfc93cdcdaed58900b7c0943f85737c77c0f74a1ec50ee28731437802572a9bf84a2e24ef4b929218921952acc8ee2f7964dfc,0x1dc04f9627c713df89e1c4f062767092518927c518e0084c518628bf5437d39401828bb145b8083c516628af145593ca29c8a28c513e1144d8dca25c5126962,0x4f9ef4276b5bc4f824e6609a0c804c39119f96be441023f1ca11cb07278083c151e08972064f0317813268308a6251860a33cef28cb5bca15c3f8940b901078,0x4698978939b99c9a1de807806be25928d893dc2614dbe5d9e9f7d2371258245f872989c226c0ca62ff26870801098a33cef28cb050b60a13c141384a06c84ffd,0xe06335fe4d160a3dc51e677942f8a14c50561fca07c84ffc27d713e989c9dbc9fb1bb5a51de28eb051ce3782228e3146f8961b8041e778321a51b652e6f28d71,0x71347828f714799de0a651860a18c53a28235bc084c003b87793ed89f0c4f16f49dcd6f0066c08939d851345923064533b2d74a07f0473c5f872b89c227c20ca,0x99e04e7e09a3c8947c127db9340c09b78ce4fbe51c81e3bc9601078a30c51f6a86fa728672021317e9081e80d7c22dff14d381cb6021304518196c2106e4b267,0xe2d77993235b2042600b0c2b8ef25803be14c553d8e804260bf4220f290f4b8aa6df91dff0c823a60e5f010980a93044381c3c0c6e48290b5b29070a2903147f,0x29171489844ceeb4c]) (by decide+kernel)
def stopd9_13:=stops 40 [0x7b47f5860bf18b0bf5870b778b0b7c83facc85f9b3ac2fc4dc7f1231fd609197e12e3f84bac2fc11a2fc6022fc11c2fde022fc1142fc109797e14208bf5808bf,0x18f0bfb83fbcb85fd9fbc2fcb747f785ba5f8738fe1cef0bf2860bf1850bf7850b7c43f8e28ff687f3691fd7bc7f26f1fc7747f11b1fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 1740 2560 [0xe9691f794fc488a4ccaf99e789461b13bb08eb8420dc96014f839dcac0dbbbb10ef04450dea9eca0bd1c286714978a4ac524e2923148f8a46d2ee94400ee159b,0xdf678338b295f14ad8a55c4b77a46e24b1039ec04538197c252a6294f14a58a51c843be0a3825286a8527e760a293b540f293706f114053ea8877a08464a165d,0x1b94c98a63c531629871bc408437a011547711010b0d40e7f2a8ee9053a404e6ca60c078053e2fc414bf8297b14bb8961b94b98a5bc52d629673bc0f296303bd,0x368a69c3bcdecf2aa38877f3ca124df4acebe87f108823b60e83084558198c2c77f3ca20c50e677c024c81fc037c65a2ca68c078053e77c414cf8299b14cb896,0xbd3842125072ef4a48044e453561126013634c128c36277e11df0841b92c9787439581b77762a802d6b7e9dd287723d941995496ecde7b8964026c0044e25e2b,0x333858aa00a9adfa70a21c50f63792f05235c03dc61a2c3ca6dc3bc11053660a0fc50762586e0113802df59f26fa81e14d38a4fc1bca6bd51de8a4dc4bc12100,0xbae522628ff73c5728db0a473cb1de2ba65284041e288b0ff4ef4492f40c9a6ff5c3c4a50d1c4812100bd394149be939d7c71390f0a710de23c603a2d2f08af0,0x8d97783bc4424538e0de2526e0a70c537e97989a20573c083c8a6ec228b309457896d4cebd3d033494800858420dc9653823ce97874789c22cc0335818ec1f89,0x2a809a467129453823d697874989c22ddae0cde063f07e16a291714819de144787fa779e497a054c9c044dae1e539e0de08829cb051c628df12c370083c01619,0xcd11a20b283480bb97d9083a49fa49fe4632a845b044f0c23de00b3c1ee65606dd0a4ac73c4053b6005dc7b1d29d714e989fc962f39ea3a6d3bc130b44083512,0xe0803461d3debc4129ff0034629fb14fb8162a8e94f98e78801a31ec7402cf2b0a7bc253d6292f14f3803ca78c53be1101777b48c83a5089fd2baa52201678a4,0x1d8ea3dd4401378454462a1f150d876053ee29d30bb4e0137802771ecb62526e1d802d6506c92ca85c6f8ba54264541e2a0b542a072160346105c48ecb2a0301,0x821064a9f650e1f3884f01221015309e3847cc07bd809bc1536073b088015308553d82013780a4bc54662a2f296545641513ad8ba71853f629d708f6081e5256,0x54c541629ff14edaf893de1d3cf5ce35006ec07bf80a9f039f9002a62a471521877dae7882079ec571293f0ec016b0547e2a071be2e951d8a8dd5041293b5a6,0xcf72542629ef08fd80123020f87013afe210aa7b108a94c3a2b4088a8dc078847b1d15ca93c22a4b4f92541e29eb1ef1588fb86fc043e0d53df503c45286b2d0,0x1108b64b3d87c9822fc0cee1052be295b426d768810c3277e9a81f164154e0743153182a5f07a294b152d95fd8aa5b041052ae10222a5701e2b9ec42a3b01e2b,0x52fe0474a9dc078ae21d3debc440810452e6420fe72a73022a9ec11052f629770d468aa3a0aba7a81f2e57108b64b360a2963159a52962a6f054d619654ce57,0xb13cca299b14cb9f368b440a50394be493ccac2677a93f890173023fe0fa37b108b608215423d8ea129832a6d297320a9eccf2c41ce222116d02570f9f54769d,0x916d4b2aa7090183eaded05598231c0e8e067f1551bff954f8aa6c14cf8b793d954b80f00afc7ff3d88552601731547bd94c98aa2c01e550e2a830ba54fe1035,0x6d6f4af783c8b9e02d6a8036e03ebc055b81d2c80f02ac3154d877da2abf155d8f6013b811d04a68d41a0853262ab70556652caabd3c4fbc227c69005ac91555,0x56b810037c08e804ee1f615698f62b956781655969de47400df090380fb3046589c1a0c557610ed40f3d954f8aa3c37e08f626782814534e9ed005ac21563802,0xc9cd29d4f9082a4275918caa116c744f2c241e00b4c1f765750447b06a2258049aa3a6c276915c482c07db8233c20d0e2abf01e55462a930024609cab6c7b059,0xa2009dc0957387600b5a382e9563a9ca8fc20a6ac3b2cf60795718571d3debc6a2a82539ec7402d32b40aa07825acd4572adf539054a11ed07ba68805a609334,0xc1a79ebf69e7167b00b584f3c242603f0c04ee0abf03a79d115c11027b005ac0804ee02afb16b2157b8abcc29d15b2aef0a18c53a42311ec115c1795758751ee,0x11157f857108f63a4bcac2c22b074e72f44dbb27bc56242e10df887e3aa7bcac0c0255fe28c1404ee1042535ee7cd6969229b202d6082646749404ee]) (by decide+kernel)
def stopd9_14:=stops 40 [0xe308dcbfbc3fde185f8c2252fc62fc97e30b4cbf0f3185f8c4172fce1a2fc61c2fdd0fe5023ffe1fd69c7f5e71fc7847f2b91ffc0fbe07f18f1f463c7f7868bf,0x6e4771b91fcb647b243e921fc62c7d18b1fc9e47e5db1f8605697e4723f8c2392fd064617e304dcbfcc3de6185d8c205f91b8f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 1087 1010 [0xf95c2537158dbd8aa5b04122b171589844bc60cc2d0e0bec44894fc45b6049795878573d88560639891e3b10338724c243611d748949f5fdc421da9ece307979,0x328cd4183b0b9585a3c2b060b2f2b43159f8acec566ef656662b2f15958ac9c244a8e254311bb88b8c45be221f084306e168b05150a5be987e650903cac8c158,0x15c74f7af110c61bc9784a9e2b5302b95a78ad2c20de2112ab8954c45d6222754744318ac0fe34bc422dc70dbabd92f1129b90568e197ce22116c967b0fdf37f,0xc507644da62567117981e43206fbdd548c2385a6c090f83fbdec422d820c710847b1d25e2254f20ad6ccf2c39c44422da52f0feb54755416912ad874978256ae,0x290570eb657069607fbbda5065bd988264f92b7f095bd8a90c14d98f667d26fe56ee15cf6215b9915b7bdba56d6eaa73690958c56ce0572b6315af81e4320a0f,0x8913907fd89f5e4e92b970876a2b9ecadec56de1bf0457362b971ecd6a45704744536e26d712b5822f7083c8e44ac60ae4c571e2b8b4b10df9863bc74328488c,0xf2bb32155b0c598b68cd24aebd510f2786fdc245641ffe35c64d92b9b1d0c95bf8adcc76321395d5845188f6235a91e8642ba71ec9795d1816573e1e4b0e9dc4,0xf7f3db95f38231bf2d95f18136292bdf15ed8af5c4b2bd31ce579e2bcb15e38562b88078cae412bc315df8aeec8390b584794c5b2bb30919a4b933492bb7021b,0x1b5d0f318d796058965b96038b00c43a6264b1bf48ae57fe3a89101c400c5b8df8232b91022be716d0be386c7c4b115cafec57ee2bf302cf79b1495f78afac28,0xe9244b12138908c1119888bc42de1fe70f8b8799c22116c9627ae048ddb6c88039bb992a49671f258461160f8b06c582e2c131b6c960784489e244b20b01c160,0xf1058ecd796238b10c587e6719696b8db9b6c961daa24211c7c8842b81e573e4560e2c3722c3323d8585e2c2b3a584e2acb054964516628af04dbe26db1227b7,0xe1091d9ba992244f9bf4962b8b10c587e244f12258afac57764201635c649924ab14898966fd258a610589e6fc2c4b095442d9dd85376256f4b1540f15c74f7a,0x915278a70d2f26e704ae657223710bb87fac3e361e6f5b4205725e58d62c6716318b17c537e26e3470b15c16238b03c1605885cc879ac58b6100f015f78b6576,0x7cb19d511ec10e8163d8f658c62c83163f8108b1ec546e2aff1ec37cb17c2b963b8458261e7316398b1bc7bc56247e1bf01101f54f78856ad215d19158591567,0x58d602c170f3b816578e12432102313ebc8f255762b970e8ae593e2c9b164b82c9337e1647848ae9c55a61a8538e4b9d9c5e9d57a81e7b37c459167412c87543,0x6cb2bc2595612095ec8b29c594625e029c612d70204e57112095ec08860c3e5625f515c74f7af1a92f57217f0ff987c9c3cf6b629788747c8c2b81f12c8754f6,0x678b32d50862c430e1ffb0ffb87ccc3e5e1e8b0f4380539c27be12db0925840ac27b29f4b6f2dc4c3d30fcc89322c87a0b31c5986f6597e74b2ecae165b8b2cd,0x3bc4bea081d95d3c98765d8e4bd5d100187cec4b2ceb1be2e807ab90c787ffc3e6e1e8f5b8e0a7584f8c25be124f0817a5e59ce2ce3166f8b36cae59ae2cd316,0x916798b]) (by decide+kernel)
def stopd9_15:=stops 7 [0x3771fd7c47fec3fa088fe8263fa81fc5ac77]
set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 202 434 [0x8865c40161f430f4f87a6c0c259de2b1614f309f584b8c24ae10434bc2d03059feb659f612cf705798242c120e076b036b81b4c12f57103f0575823fc0ece2fb,0xa200f12cb46c6f8ba3510bbfdd84afe219f12f13292ff1d3d92f2d88156b91529a5e9dc968b9de974948782d131687bd96859d2d07048d624670447e223b10cd,0xe2084ee44f87ec822a9ec740a38c51be09bbc4dd60869c0f5581bfb031e6053ec092f8412cae91691916c44b47c15f6091303b781b7c156d80f1159044978ac4,0x15d585711793d888a73c9daba201712cb49c6f8bacf0a72c0881481e2b8e9ef5]) (by decide+kernel)
def stop_d_9:=((((stopd9_0++stopd9_1)++(stopd9_2++stopd9_3))++((stopd9_4++stopd9_5)++(stopd9_6++stopd9_7)))++(((stopd9_8++stopd9_9)++(stopd9_10++stopd9_11))++((stopd9_12++stopd9_13)++(stopd9_14++stopd9_15))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA (LA stopl9_0 stopl9_1) (LA stopl9_2 stopl9_3)) (LA (LA stopl9_4 stopl9_5) (LA stopl9_6 stopl9_7))) (LA (LA (LA stopl9_8 stopl9_9) (LA stopl9_10 stopl9_11)) (LA (LA stopl9_12 stopl9_13) (LA stopl9_14 stopl9_15))))
def stop_x_9:=toC256 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:607=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 280 280 607 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=607) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 40 [0x7f9c3fa21fc20fe19e3fa41fec0fe387f8c3f961fc50ffa87f2351fc3947f0eb1fc2947f0fb1fc3047f1331feb0ff007f1051fc30fe007b543fd01ff90fe207f,0xc0fec07f183f9c1fc5e47f0bf1fde0fe507f12f1fc2847f583f821fc374]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 1513 283 [0xe79e6233cf31d2cbf8dcc0f28ae53daf0d416d9e9a1f1cf3cf3cf303ca2b94f6533cf3407c836d8e79e79a59e798e975e05b8dcc0f28ae53dab0d416d941a1f1,0x33cd15d2a9683d899a6ec940f28ae20db90b6f30f8e79e79e79e79e79e79e79e799c61411519d249a16e8343f9e79e79e6679e72ca51a503ca2be617d81fb639,0x503c129ec4da42dbcc3e39e631954679e7989d3dd76940f28ae07f3b79e7999e72cb503e503ca2b88b497de61f1cf303ca2b973cf3cf30f76cb9e750a141150a,0x890b6f30f8973cf30a173cccf3cc57281e07ca7bced99a3310e965d40f940f29ec55e4aaf987c40fcf3ccf79e79e66798af6ca1730a846304cc2a1d2cb0428ae,0xe79e7992fd8d03e515ca7bced99a598e96581f28ae53d8cd4965f987c457ccf7999e667999e79e607db2e66686325f6d143f31d2cb0552903cbb4b6515ca7b17,0x91724acdb03e6cc9f73ed12949e54195424b9e750a141145a4959e79a94c4bef5f9807e6660af98d4c9447d845acdb4dbd1ae8724b2922116c0f89730b9e6142,0xac726601f99982be638f2c9a2edcfb552d81f773cf333cc28ddb65be5a4d4885492ca0794571ba903e5bf639e60794572e79e798e04f26286b26ca6d46ea6f56,0x9b265572cd72dd799807e69ff9cf30f658ed48acdf0d0989573624fa9129976e4422d81f1cf318caacf3cf3cc937dba68496eb691725649b327dc88e4bc729a4,0xa6c92ca0794f6051fe903e5b57103cb9e799ef3cf32109c4d135ab62b6a34d6df0d23649a9b607ced93f250f947a53e95755e56d961a59692e79e68af4ce798a,0xb423e49d92c64bf934e55d01944652194ce543958a457c964a5ab96ee4b98797384658b5934b9fb2c76962b95733b650f973cccc28c5b51a1e9a4e481f928f48,0x86d9edc4dc6d21a4969d7a94673cf302abe72da661eca48c99a09e90f38a5039482542917198a25a1972a4422d81f12e79e798533cf32ad1bb5c36336d374b7c,0xf96c3c457ccf79e7992d4c2691aedb2db5dba9a40491d24f496c0f9f12844a33293ca6d2a3cab12b4cb0f32f68a5b797465e092e68b9e71bc82992650f38d3ad,0x2c2cb4522df4ba52e9cbdb2fdcbf932e4a66a76973572c46e79fb2911259b665e676ca1fcf3cc5ada8de6d25e4101948a53f9586464265f2ca2b94f620491e40,0x122352aeb54b1922116c0f8d1cd012e2cbe32e9730b9e6126899a9daf9afdb5db99bc9bcda42490b24e495325cc97521a321e814a272924a692a1caa32b1cae7,0x7963851a99ac5ae5b9821c727a4a0728acdb03eaed74fb7425e597f260e92acea144159807e6220da675aa1ac1b25a3f5a14f3ecc4928673cccf9540486c49f,0x5a11b26a487549f92854a3b2974ababf2d04b6b2ebcbdb301cc2d2503ca527303e5bf68121176a96b46bc6a3d81d12844d46ce4756601974a07948ce607cb6ae,0xca750b357bcc15ca5da0a141f68c46df6fa690d249c85f4fb36a4b59cf338e5533276487a612a84b032d148845b03e36f34ccbb3302cba533a865aadad9af9b6,0xa885a9a42c92324f49ec13f957e471a47a2614974a2b954ccbc5981f2d878ae58e679ac6dfcd22a49791b607c3d38953255895aa5bf9f6f0cbf1306cc43250a0,0x9586965a5a696da5c99ae65eb980e61798b27311345cd29b763487924e4a093a643fe43d339506556958657496d65c891ea980a61698ae6ad928af981f2dfb12,0x9a5b6971a5d99577ee613989e63c9a849a27daa1a9a34b9fb2b669734396abcdeed0ab92224b9e65ac94bd934e4e093ba6bd910490f4e25469575e64285b650f,0xbe93564eb93e2506915f95764a5a296ca5c2974a5e5981e61f98ce64892d7929ee5e2cc0f96c3ea229ef3452cd933ccfed32e4e193ba4fc91296ca07c3d9696,0x151a3480d08892264b29]) (by decide+kernel)
def stopd10_1:=stops 1 [0x687f]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 37 887 [0x10b45cd27b4e8d35e4ed93ea508912090f5525a496d25c497525e792099886635992a6da929ef303e5b57]) (by decide+kernel)
def stop_d_10:=(stopd10_0++stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LA stopl10_0 stopl10_1)
def stop_x_10:=toC256 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:41=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=41) (nx:=stop_x_10) (stoph 22 283 [0x5cf3cf3cf3cf3cf3cf3cf3cf3cf3f8dcf3]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 8632405420985155584
def wit : Circuit := ⟨[⟨.and,[5,4]⟩,⟨.or,[0,2]⟩,⟨.and,[3,0]⟩,⟨.not,[6]⟩,⟨.and,[4,7]⟩,⟨.and,[9,7]⟩,⟨.or,[11,1]⟩,⟨.and,[1,8]⟩,⟨.and,[3,4]⟩,⟨.or,[10,5]⟩,⟨.or,[14,12]⟩,⟨.and,[16,15]⟩,⟨.not,[13]⟩,⟨.and,[17,18]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 17) (p1 := 49) (p2 := 51) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127657__k14

theorem PEqualNP.Outside.V_meta_127657__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8632405420985155584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8632405420985155584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127657__k14.upper, PEqualNP.Outside.V_meta_127657__k14.lower⟩
