import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127515__k13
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
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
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
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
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
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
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
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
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
def g_bank:List (List Nat):=toC16 [0xaaaa0000aaaa0000,0xff00ff0000000000,0xffff000000000000,0xff000000ff000000,0xfff0fff0fff0fff0,0xffffff00000000,0xcccccccc00000000,0xaa00aaaaaaaaaa,0xff00000000000000,0xfff0fff0f0f0f0f0,0xfff00000fff00000,0xaaaa0000,0xfcfcfcfcfcfcfcfc,0xffff0000,0xff00ff00000000,0x3030303030303030,0xaa0000aaaa0000,0xf000f0f0f0f0f0,0xfffffffff0f0f0f0,0xf0f0f0f00000000,0xcccc0000cccc0000,0xaaaa000000000000,0xff00ff00,0xfcfc0000fcfc0000,0xfcf0fcf0fcf0fcf0,0xcccccccccccccc,0xaaa00000aaa00000,0x22222222aaaaaaaa,0xff0000ffff0000,0xff00ff00ff00,0xcfcfcfcf00000000,0xf0f00000f0f00000,0xcc00cc00cc00cc00,0xffffffffff000000,0x3333333300000000,0xaaaaaaaaaaaaaa,0xcccccccc,0xf000f000f000f00,0xf0f0f0f0,0xcccccc00cccccc,0xcccccccccccc,0xffff0000f0f00000,0xf000f000f000f000,0xffffffffff00ff00,0xf0f0f0f000000000,0xffff000000ff0000,0xfffff0f0f0f0f0f0,0xa8a80000a8a80000,0xfafaf0f0f0f0f0f0,0x4444cccccccccccc,0xa0a00000aaaa0000,0xfcfcfcfcf0f0f0f0,0xf000f000f000f0,0xfff0fff000000000,0xa0a00000a0a00000,0xff00ff000000ff00,0x3300330033003300,0xfff0f0f0f0f0f0f0,0xaaa0aaa0aaa0aaa0,0xeeeecccceeeecccc,0xa8a8a8a8a8a8a8a8,0xaa000000aa0000,0xf0f00000ffff0000,0xfcf00000fcf00000,0xff000000ffff0000,0xffffffffcccccccc,0x3330333033303330,0xf0f0f0f0f0f0f0,0x5555ffff00000000,0x30303030f0f0f0f0,0xfff00000f0f00000,0xff0fff0f00000000,0x33303330fff0fff0,0xccccccccfcfcfcfc,0xcccc000000000000,0xff00ff00cc00cc00,0xff00ffff00ff00,0x5050f0f05050f0f0,0xff55000055550000,0xa0a0a0a0aaaaaaaa,0x5050f0f0f0f0f0f0,0xaa000000aa000000,0xffffffffaaaa0000,0xfff0f0f0fff0f0f0,0xf0f00000f0f0000,0xffffffff30303030,0xcc000000cc000000,0xf0f0f0f0f0f0,0x22220000aaaa0000,0xffaaff00aaaa0000,0xfff0000000000000,0xf0f000000000000,0xf0f0f000f0f0f0,0xff00ff0033003300,0x33003300ff00ff00,0xccffccff00000000,0xeeeecccccccccccc,0xffff0000ff000000,0xaa00aaaaaa00aa,0x20202020aaaaaaaa,0xfcfcfcfc00000000,0xff00ff000f000f00,0xffffff00ff00ff00,0x2222000022220000,0xffcccccccccccccc,0xececccccececcccc,0xff000000ff0000,0xff00330033003300,0xff33333300000000,0xffff000033330000,0xa0a00000a0a0000,0xff000000,0xaaa0aaa0aaa0aaa,0xffff000055550000,0xccc0ccc0ccc0ccc0,0xffff00000f0f0000,0xa000a0aaaaaaaa,0xcc00cc00cc00cc,0xa8a00000a8a00000,0xffccffccffccffcc,0x5500ff00ff00ff00,0xfcfc000000000000,0xfc000000fc000000,0x55550000ffff0000,0xffffcccccccccccc,0xf000f0fff0fff0,0xcc00cccccccccc,0x33330000ffff0000,0x30f030f030f030f0,0xfff0fff0fcf0fcf0,0xff0f00000f0f0000,0xc0c0c0c0c0c0c0c0,0xcccccccc0000cccc,0x5f5fffff00000000,0xff00ff005500ff00,0x3333333333000000,0xf0f0f0f0fff0fff0,0xcccccccccc00cc00,0xff000000000000,0xffffffffa0a00000,0xfcfcfcfc,0xfff0fff0fff0,0xff30ff3030303030,0xeeeecccc00000000,0xcccccccccc000000,0xafaf0f0faaaa0000,0xfafaf0f0fafaf0f0,0xfcccfcccfcccfccc,0xffccccccffcccccc,0xff000000ff00,0x5454fcfc5454fcfc,0xcfcf000000000000,0xcfcf0000cfcf0000,0x33333333cccccccc,0xff0f000000000000,0xf0f0000000000000,0xcfcfcccccccccccc,0x2222aaaaaaaaaaaa,0xa0a0aaaaaaaaaaaa,0xc0c0c0c0c0c0c0c,0xf0000000f0000000,0xf0fff0fff0fff0,0xff55ffff00000000,0xff00ff00aa000000,0xfc00fcfcfcfcfc,0x3333ffff00000000,0xcccccccc0c0c0c0c,0xcc00cc0000000000,0xff333333ff000000,0xcccc0000ffff0000,0x5550fff05550fff0,0xf0f0f0ff0f0f0f0,0xaaaa000000aa0000,0xf000f0f0f000f0,0x4444cccc4444cccc,0x3333000033330000,0xffaaff00ffaaff00,0xcf00cf00cf00cf00,0xeeeeccccaaaa0000,0xf0000000f000000,0xc0c0cccccccccccc,0x30303030fcfcfcfc,0xfff0fff0f0f0fff0,0x3333000000000000,0xa0a00000aaaaaaaa,0xffffffffaa000000,0x55ffffff00000000,0xffaaff0000000000,0x3f003f003f003f00,0xfcf0fcf000000000,0xff33000000000000,0xffffffff33003300,0xaaaa0000a0a00000,0xffff00ff00ff00,0xff00ff00fff0fff0,0xa8a0a8a0a8a0a8a0,0xffccffcc00000000,0xccc0ccc0ccc0ccc,0xaa00aa00aa00aa00,0xa000a0aaa0aaa0,0x3333333322220000,0xf0f0f0f0a0a00000,0xf0f0f0f0a0a0000,0xfcfcfcfcfcfc,0xfcfcf0f0f0f0f0f0,0x20200000aaaa0000,0xffff0000cccc0000,0xf000f00ff00ff00,0x3300000033000000,0xcccccccc00cc00cc,0x30300000ffff0000,0x22aa22aaaaaaaaaa,0xaaa0a0a0aaa0a0a0,0x8888000088880000,0xff330000ff330000,0xccff0000ccff0000,0xccff000000000000,0xf000f0000000000,0xf0fffff00000000,0xfcccccccfccccccc,0xaa00aa00aa00aa,0xfc00fc00fc00fc00,0xffffff00ffffff00,0x5500ff005500ff00,0xfcf0fcf0fcf0,0x5450fcf05450fcf0,0xa00000aaaa0000,0xc0cccccccccccc,0xff000000fff0f0f0,0xffffffff00ff00,0x22202220aaa0aaa0,0xafaf0f0fa0a00000,0xaaff00ff00000000,0xaa000000aaaa0000,0xcccccccc88880000,0x444ccccc444ccccc,0xfcf0000000000000,0xfffcfffcf0f0f0f0,0x555fffff00000000,0xffffffff000000,0xf000f0fcf0fcf0,0xdddd000055550000,0x22222222aaaa2222,0xf00000ffff0000,0xfff0fff0,0xff33ff3300000000,0xa000a0a0a0a0a0,0xf00ff000f00ff00,0xeecccc00eecccc,0xfffafff0f0f0f0f0,0xff00000033000000,0xfafaf0f000000000,0xafaf0f0f00000000,0xf5f0fff0f5f0fff0,0x5555ffffaaaa0000,0xffff00cc00cc00cc,0xffff330033003300,0x3300ff00ff00ff00,0xff000f000f000f00,0xf0f0fff0fff0fff0,0xa0a00000aaa00000,0xf0ff0f0f0f0f0f0,0xccfcccfc00f000f0,0xa800a8a8a8a8a8,0xffffffff00f000f0,0xccc00000ccc00000,0xfff0ff00f0f00000,0xaa00000000000000,0xf0fcf0fcf0fcf0fc,0xf0f0f0f0fcfcfcfc,0xf0f0f0f0f000f00,0x220022aaaaaaaa,0xa000a0a0a0a0a,0xfff00000fff0000,0xaaaa0000aaaa,0xff333333cc000000,0xff00000000ff0000,0x20202020a8a8a8a8,0x3ffffff00000000,0xddddffff00000000,0xbb003300bb003300,0xbbbb333300000000,0xcc44cccccc44cccc,0xffaaff00ff00ff00,0x33ffffff00000000,0xfff0fff0f5f0fff0,0xffff0000000f0000,0xfcfc0000f0f00000,0xfcfcfc00fcfcfc,0xffff303030303030,0xff303030ff303030,0x33333333ff00ff00,0xffffff00cccccc,0xff00ffcccccccc,0xff000000cc000000,0xffffffffaaa00000,0xff0000000f000000,0xfcf0f0f0fcf0f0f0,0xfff0f0f000000000,0xff0f0f0f00000000,0xfffff00000000,0xa0a0a0a0aaa0aaa0,0xcc00cc00ff00ff00,0xfff00000,0xf0fff0ff00000000,0xff00ff00f000f000,0xf000f000ff00ff00,0xff0f0f0fff000000,0xf0fff0fff0f0f0f0,0xf0f00000fff00000,0xf0f0f0f0fffff0f0,0xfaaafaaafaaafaaa,0xf000f0f0f000f0f0,0xfefefcfcf0f0f0f0,0xcceecccccceecccc,0xdfdf000055550000,0xccff000000ff0000,0xffffffff0f000000,0xf0fffffff0f0f0f0,0xf0000000f0f0f0f0,0xff5f000055550000,0x30f0f0f030f0f0f0,0xffffffff33000000,0xccccccc0ccccccc,0xffccccccff000000,0xa0aaaaaaaaaaaa,0xfaf0f0f0faf0f0f0,0xf0f0f0f0fafaf0f0,0x3f3f3f3f00000000,0x33ff33ff00000000,0xfff0fff00000000,0xccccccccffffcccc,0x33000000ffff0000,0xff00ff00ffffff00,0xff00ff00ff00ff0,0xf5f50000f5f50000,0xff0f0000ff0f0000,0xfdf0fff0fdf0fff0,0xfff0fff05550fff0,0xffffff00aa0000,0xeeecccccaaa00000,0xfcfcfcfcfcfcfc,0xff03000003030000,0xfffffff0f0f0f0,0xff000000f0f0f0f0,0xfcccccccfcfcfcfc,0xff0f0000000f0000,0xfc00000000000000,0xccccccccccccc,0x33303330fcf0fcf0,0xdd00ff00dd00ff00,0xf4f4fcfcf4f4fcfc,0xb0b03030b0b03030,0x4c4ccccc4c4ccccc,0x5f00ff005f00ff00,0xaf000f00af000f00,0xa0f000f0a0f000f0,0x55ff0000ffff0000,0xaa00ff000000ff00,0x44440000cccc0000,0x44cccccccccccccc,0xffffffaaaa0000,0xffff000003030000,0xfcfc000000fc0000,0xffff000030300000,0xcc000000ff00ff00,0xfff0000033300000,0xfff0fff033303330,0xff000000ffcccccc,0xfffffffff0000000,0xffffffff00cccccc,0xfff0f0f0,0xffffffff00f0f0f0,0xff00ffff000000,0xcccccc00000000,0xccffffffcccccccc,0xeeeecccccceecccc,0xfc0000fcfc0000,0xa000a0a8a0a8a0,0xff0fff000f0f0000,0xf00000fff00000,0xf00000f0f00000,0xccccc000ccccc,0xcccccccc4444cccc,0xffffffff00aa0000,0x22aa000022aa0000,0xaa220000aa220000,0xa0aa0000a0aa0000,0x30303030ff30ff30,0xffcc000000000000,0xffccffccffcc,0x3300ff003300ff00,0xaaaa0000aa000000,0xff00ff00cc00cc,0xffff00f000f000f0,0xff000000f0000000,0xffffff00f0f0f0,0x3333333333003300,0xf0f0f0f000f000f0,0x2020aaaaaaaaaaaa,0x30003000ff00ff00,0x30303030ffff3030,0xcc0000ffff0000,0xa0a0a0a0a8a8a8a8,0xfffffffff0f00000,0xff00ff000f000000,0xa0aaa0aaaaaaaaaa,0xf0f0000ffff0000,0xff00ff00ffff0000,0xfcfcfcfcfcf0fcf0,0x33003300ff003300,0xa0a0a0a0aaaaa0a0,0xffccffcccccccccc,0xc0f0c0f0c0f0c0f0,0xaaaaaaa0aaaaaaa,0xfff0ff00fff0ff00,0xf0ff0000f0ff0000,0xf000ff00f000ff00,0xf0fff0f0f0fff0f0,0xfaf0faf0faf0faf0,0xaaaaa0a0aaaaa0a0,0xfffff0f0fffff0f0,0x22eecccc22eecccc,0x5550fff0fff0fff0,0xff30333033303330,0xcccfcccfcc000000,0xeeeecccc22220000,0xeeeecccc,0x44ffccff00000000,0xffffffff4444cccc,0xfafaf0f0,0xffffffff5050f0f0,0xfaf0f0f0f0f0f0f0,0xffaa000000000000,0xffaaff0000aa0000,0xffffffff5500ff00,0x55000000ff000000,0xff550000ffff0000,0x4444cccc4c4ccccc,0xfcf0fcf0,0x220000aaaa0000,0xccffccffcc000000,0xccee0000eeee0000,0xfff0fff000f0fff0,0xa0aa0000aaaa0000,0xaaa00000a0a00000,0x5550fff05050f0f0,0xf0fff000f0f0f0,0xfff50000f5f50000,0xaaffff00000000,0x3333cccccccccccc,0x30303030fcf0fcf0,0xaaa00000aaaaaaaa,0xa0a00000aaa0aa00,0xa0a0a0aaaaaaaa,0xff0000ff000000,0xffffffff22220000,0xaa000000,0xf0faf0f0f0faf0f0,0x8888000000000000,0xa0a000000000000,0xaa000000000000,0xaaa0000000000000,0xaa000000ff00ff00,0xcc000000ffff0000,0xaaaa000022220000,0xffff0f000f000f00,0xfff0f0f0ff000000,0xffffffffcc000000,0xf0ffffff00000000,0x33333300000000,0xcc000000cccccccc,0xf0f0f000000000,0xf0f0f00000000,0x3030f0f0f0f0f0f0,0xff00fff0fff0fff0,0xf0f0f000f000f00,0xff00ff0003000300,0xcf00cf0000000000,0x20202020aaaa2020,0xf3f0f3f0f3f0f3f0,0xff00ff00cc000000,0xf0f0f0f0c0c0c0c,0x20202020a0a0a0a,0xf000f0ccfcccfc,0xc000c0cccccccc,0xff0000ccff0000,0xf00000f0f0000,0xa000a0aaaa00a0,0xf000f0ffff00f0,0xf0000000ff00ff00,0xf0f00000fff0ff00,0xf0f0ffff00000000,0xf0000000ff000000,0xaa00aa00,0xfcf0fcf0f0f0f0f0,0xf0f0f0f00000f0f0,0xf000f00,0xff00ffff00000000,0x3300330000000000,0xf000f00000000000,0xa00ff000a00ff00,0xeecceecceecceecc,0x50f050f050f050f0,0xf0c0f0c0f0c0f0c0,0xa000a000a000a000,0x3000300030003000,0xff0fff00ff0fff00,0x44cc44cc44cc44cc,0xff00f000ff00f0,0xaaaaaa00aaaaaa,0xecccccececcccc,0xfff0fff0a0a00000,0x44cccccccccccc,0xbbb0333033303330,0xff54fffc5454fcfc,0xccccccfcfcfcfc,0xff33333333000000,0xcccccccc00cccc,0x20202020a8a0a8a0,0xfff0303030303030,0xececcccca8a00000,0x22202220a8a0a8a0,0xcccc8888cccc,0xeeeecccc00ee00cc,0xeeee000000000000,0xbbbb3333bb003300,0x44ffccff4444cccc,0xaf0f0f0faa000000,0xffa0ff00a0a00000,0xf5ffffff00000000,0xff50fff05050f0f0,0xcceecccc00aa0000,0x77770000ffff0000,0xf5f50000ffff0000,0xffaa0000ff000000,0xf0faf0f0f0f0f0f0,0x8888cccc0000cccc,0xaaffffffaaaa0000,0xff00ffaaaa0000,0xff00ff00aaaa0000,0xfcfcfcfcf4f4fcfc,0x55ffff00000000,0xa80000a8a80000,0xfcfcfc00000000,0xff000000fffcfcfc,0xff03030300000000,0xfc000000fcfcfcfc,0xfcfc00fc00fc00fc,0x30ffffff00000000,0xcfcf000000cf0000,0xffffff00303030,0xcfcfcf00000000,0xff30303000000000,0xff30303030303030,0x30ffffff30303030,0xff30000030300000,0x3030ff30ff30ff30,0xffff0000030f0000,0xfffcf0f0f0f0f0f0,0x33ffffff33003300,0x3330fff0fff0fff0,0x3333ffffff00ff00,0x4c4ccccc4444cccc,0xcceecccceeeecccc,0xfdfd0000f5f50000,0x22200000aaa00000,0xcccc000033330000,0xcccf0000000f0000,0xcccc000000ff0000,0xffffffcccccccc,0xff00000033330000,0xa0a00000a8a80000,0x3333ff33ff00ff00,0x444ccccccccccccc,0xcccccccc88800000,0xffa0ff00aaa00000,0xa00000aaa00000,0xff0fff00ff0fff0,0xfff0333033303330,0x5f55ffff00000000,0xcccccc0ccccccc,0x5f00ff005500ff00,0x33ffffff33000000,0xccff00ffcc000000,0xfff0fff000f0f0f0,0xf0fcfcfcf0f0f0f0,0xf0303030f0f0f0f0,0xccccccc0c0c0c0c,0xfff000f0fff0f0f0,0xff5f00005f5f0000,0xf0fff0f0f0f0f0,0xfff0f0f0f0f0,0xfff000f0f0f0f0f0,0x55550000ff550000,0x5050f0f05550fff0,0xcfcfcccccccfcccc,0xffccffcccccccc,0x3333ff00ff00ff00,0xffcccccccccccc,0xfff0fcf0fcf0fcf0,0x3030333033303330,0x300ff00ff00ff00,0xccc0000000000000,0xaaa22222aaa22222,0xfff3333300000000,0xee00cc00ee00cc00,0xcccceeeecccc,0xfa00f000fa00f000,0xa0000000a000000,0xff00ffaaff00,0xff00ff00aa0000,0xff00ff00ffaaff00,0xffff0000c0c00000,0xffffc0c0c0c0c0c0,0x3f3f000000000000,0xfcfcfcfc00fc00fc,0xcf000000cf000000,0xffff0000cc000000,0xffffcc00cc00cc00,0x33ff000000000000,0xffff000000330000,0xffff000000cc0000,0xffff000033000000,0xccff00ff00000000,0xcc000000ff000000,0xffff0000f0000000,0xfffff000f000f000,0xfff000000000000,0x8880000088800000,0xaaa00000,0xffff000000f00000,0xffff00000f000000,0xffff0000f0ff0000,0xf00000000000000,0xf000f000f00,0xf0ff000000000000,0xff000f00ff00,0xccffffff00000000,0xfffffff00000000,0xcccc0000cc000000,0xcccc00cccccc,0xaaaa0000ffaaff00,0xf0f0000000f00000,0xf0f0000000f0000,0xcc000000cccc0000,0xcccccc0000cccc,0xff00cc00cc00cc00,0xf0f0fcfcfcfcfcfc,0xcc00ff00ff00ff00,0xf00ff00ff00ff00,0xff00f000f000f000,0xf000ff00ff00ff00,0xf0f000f000f000f0,0xf0fff0f0f0f0f0f0,0xc0c00000ffff0000,0x2aa02aaaaaaaaaa,0x20aa20aaaaaaaaaa,0xa0a0a0a,0xfcf00000fcf0,0x22aaaaaaaaaaaa,0x300030f0f0f0f0,0x330000ffff0000,0x220022aaaa0022,0xa8a8a0a0a8a8a0a0,0xfcf0fff0fcf0fff0,0x20202020a0a0a0a0,0x22002200aa00aa00,0x22002200aa00aa,0x33000000ff000000,0x33ff33ffff00ff00,0x33300000fff00000,0xf000f030f030f0,0xf0f00000fcfc0000,0x88008888888888,0xf0000000ffff0000,0xcc0ccc0c00000000,0xf0ff0000ffff0000,0xf0f000000f0f0000,0xfcf0fcfcfcf0fcfc,0x30f030f0f0f0f0f0,0xf3f0f3f0f0f0f0f0,0xc0f0c0f0f0f0f0f0,0xccff0000ffff0000,0xcceecceeeeeeeeee,0x22002222222222,0xf0faf0fafafafafa,0xf050f05050505050,0xaaa0aaaaaaaaaaa,0x3030303030f030f0,0xa0a0aaa0aaa0aaa0,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffcc0000ffcc0000,0xffccffcc,0xffffffff00cc00cc,0xfffffffff000f000,0xffffffff0f000f00,0xfc00fc0000000000,0xc000c000c000c00,0xf300f300f300f300,0x33ff000033ff0000,0xffccffcc0000ffcc,0xcc00ccffff00cc,0x33003300ffff3300,0xfcfcf0f0fcfcf0f0,0xcc00ff00cc00ff00,0xffccffccff00ff00,0xffffffff0f0f0000,0xc0ccc0ccc0ccc0cc,0xcc00cccccc00cccc,0xaa0000aaaaaaaa,0xfcfcfcfcf0f0fcfc,0x8888888888888888,0xeee0ccc0eee0ccc,0xaa00aa00aa00aa0,0xfff5ff00fff5ff00,0xa000f0f0a000f0f0,0xa0f0f000a0f0f0,0xa2a0a2a0a2a0a2a,0xeccceccceccceccc,0x8aaa8aaa8aaa8aaa,0xfaaafafafaaafafa,0xaaa0a0a0aaa0a0a,0xcececececececece,0xff0aff0aff0aff0a,0xf500f500f500f500,0x55ff000055ff0000,0xf050f050f050f050,0xff550000ff550000,0xfc00fc00fc00fc,0xaa0aaa0aaa0aaa0a,0xf0000000f00000,0xcfcfcccccfcfcccc,0x2222222222222222,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xffff0000ffff00,0xffffaa00ffffaa00,0xaa000000aa00,0xffff00aaffff00aa,0xaa000000aa,0xcccc4444cccc4444,0xff00ffaaff00ffaa,0xff005500ff005500,0xfff00000fff0,0xa0aaa0aaa0aaa0aa,0xffff0f00ffff0f00,0xff00f000ff00f000,0xaaaaaa00aaaaaa00,0xcccccc00cccccc00,0x3333330033333300,0xaaaa00aaaaaa00aa,0xaa00aaaaaa00aaaa,0xffffcc00ffffcc00,0x5050505050505050,0x5500550055005500,0xf0f00000f0f0,0x55ffffaaaa0000,0xeecccc00000000,0xff000000ffeecccc,0xff11333300000000,0xeecccceeeecccc,0xee000000eeeecccc,0xaaff00ffaaff00,0xffaaff0000aaff00,0x44eecccccceecccc,0xccee000000aa0000,0xffaa000000aa0000,0xaacccccceecccc,0x44eecccccccccccc,0x55aaff00ff00ff00,0x4444cccc88880000,0x5050f0f0a0a0000,0x5450fcf0fcf0fcf0,0xaaeecccc00cccccc,0xff00ffffaaaa0000,0xcccccc88cccccc,0xccccccaaeecccc,0xfc54fcfc5454fcfc,0x88cccccc88880000,0x2233333322220000,0xa0f0f0f0a0a00000,0xa0f0f0f0a0a0000,0xaaeeccccaaaa0000,0xaaaf0f0faaaa0000,0xaaff0000aa0000,0xaaff00aaaa0000,0xccecccccececcccc,0xa8a8a8a8a8a8a8,0xff57000057570000,0xa800a8a8a800a8,0x20200000a8a80000,0xfcccccccfc000000,0x300fff0fff0fff0,0xcfcfcfcfcfcfc,0x2aaaaaaaaaaaaaa,0xaa00aaa8aa00aa,0xfc54000054540000,0xa8a8a8aaaaaaaa,0x3ab0000abab0000,0xa8fcfca8a8fcfc,0xa8aaaaa8a8aaaa,0xaa202020aaaaaaaa,0x2220aaa0aaa0aaa0,0x2220fff0aaa0fff0,0xdddf0000555f0000,0xddd0000055500000,0x2220aaaaaaa0aaaa,0x222aaaaaaaaaaaaa,0xff5f0000555f0000,0x22a022a0aaa0aaa0,0xa0aaa0aaa0aaa0,0x22202220aaa02220,0xa000a0aaa000a0,0xa0fff0aaa0fff0,0xff50000055500000,0xa0aaaaaaa0aaaa,0xff0cffcc000ccccc,0xaaa0aa00aaa00000,0x22222222aaa22222,0xa0a0a0aaa0a0a0,0xa000a0aaa0a0a0,0x33333333000000,0xcc333333cccccccc,0xf00f0f0ff0f0f0f0,0xaaa000a0aaa0a0a0,0xeeeecccc4444cccc,0xee00cceeeecccc,0xffff000022220000,0x44440000ffff0000,0xffffcccc4444cccc,0x5f5f000000000000,0xa0a00000ffa0ff00,0xffff0000a0a00000,0xfa00f0fafaf0f0,0xfafaf0f000fa00f0,0xf0f0fafaf0f0,0x5050f0f0fafaf0f0,0x5050f0f0ff50fff0,0xfffff0f05050f0f0,0xfaf0f0f000000000,0x55ffffff50f0f0f0,0xaaff00ffaa000000,0xffff0000aa000000,0xffaaff005500ff00,0xff55000000000000,0xaa0000cceecccc,0xffff000000aa0000,0x55000000ffff0000,0xffffff005500ff00,0xf8f8f0f0f0f0f0f0,0xc4c4cccccccccccc,0xcc44cccccccccccc,0xaaee00cc00cc00cc,0xaa22000000000000,0x5555ffffff00ff00,0xaaaa0000ff00ff00,0xff000000aa000000,0xcccc000044440000,0xff000000ffaa0000,0xff00000055000000,0xff00aa00ff00,0xcc00ccaaee00cc,0xff55ffffff000000,0xaaaa000088000000,0x88000000aaaa0000,0xaaaa000000880000,0x880000aaaa0000,0x20200000a0a0000,0x22000000aa0000,0xa8a80000a0a00000,0x88aa000000aa0000,0xaa000088aa0000,0xa0000aaaa0000,0xaaaa0000000a0000,0xaaaa00000a000000,0xaaaa0000a0aa0000,0xa000000aaaa0000,0x8080000088880000,0xa0000000aa000000,0x22000022220000,0xa00000a0a00000,0xf0faf0f0fafaf0f0,0xa00000a0a0000,0xf050f0f05050f0f0,0x4444cccccc44cccc,0x30300000fcfc0000,0xff00ff000300ff00,0xaa00aaa8aaa8aa,0xfc54fc5454545454,0xfc00fcfcfc00fc,0xcf0000cfcf0000,0x20002000aa00aa00,0xdf00df0055005500,0xffcfcfcfff000000,0xcfcfcfcfcf000000,0x30303030ff303030,0x8a008a8a8a8a8a,0x30300000ff300000,0xff30ff303030ff30,0xfff0fff030f030f0,0xccf0ccf0fcf0fcf0,0xffdd000055550000,0xfff0fff0fcf0f0f0,0x22022202aa0aaa0a,0x20222220a0aaaaa,0x22222222aa00aa00,0x33330000ff000000,0x33003300cc00cc00,0xcc00cc0033003300,0x33330000cccc0000,0xaa00aa88888888,0xff0000cccc0000,0xf000f0ccf0ccf0,0xa0a00000a8a88888,0x33f033f0fff0fff0,0xfff0ff00fff00000,0xaaaaaaaaaaa00000,0xccccccccccc00000,0xcccccccc000ccccc,0x222a222aaaaaaaaa,0x33303330fff03330,0xf000f0fff000f0,0x80008088888888,0xcc4ccc4c44444444,0x22a222a2aaaaaaaa,0xa0aa0000aaaaaaaa,0xa0aaaaaaaaaaaaaa,0xa0aa00aaaaaaaaaa,0x8080000088888888,0x4c4ccccc44444444,0xa0000000aa00aa00,0x5f00ff0055005500,0xa00aa0a0aaaaa,0xfff0fff0fff0f0f0,0xa000aaa0a0aaaa,0xc0c0c0c00c0c0c0c,0xf000f0000f000f00,0xa0aa00aaaaaa00aa,0x33cccccc33cccccc,0xccffffffcc000000,0xff0f0f00ff0f0f0,0xfffffff0f000000,0xf0f0f0fff0f0f0,0xf000f0fff0f0f0,0xa0a0a0a0a0a0a0,0xa0a0a0a0a0a0a,0xaaaaaa00000000,0xaa222222aaaaaaaa,0xaaa0a0a0aaaaaaaa,0xf0f0f0f0faf0faf0,0xaa00aaaa00aa00,0xcceeccee00000000,0xff00ff00dd00dd00,0xfcf4fcf4f4f4f4f4,0x30b030b0b0b0b0b0,0xff00ff005f005f00,0xf0fa0000fafa0000,0xfaf0000afaf0000,0xfff5f0f0f5f5f0f0,0xa0f0f0a0a0f0f0,0xaa00aa0000aaaa,0x33cc33cccccccccc,0xff00ff0f0f0f0f0,0xcc00cccc00cc00,0xcc00cc0000cc00cc,0xa0a0aaaaaaa0aaaa,0xaa222222aaaa2222,0xa0a0a8a8a8a8a8a8,0xa000a0a0a000a0,0xa000a0a0a000a,0xa0a0000,0xffaaff00,0xc0c0c0c0ffffc0c0,0xfcfc0000,0x3000300ff00ff00,0x3030000ffff0000,0xfcfcfcfc0000fcfc,0xa2a2a2a2aaaaaaaa,0xff00ff000c000c00,0xff00ff0030003000,0xf0f0f0f0fcf0fcf0,0xcc00cc00ffffcc00,0xffccffcc00cc00cc,0xffccffcc33003300,0xfcfcf0f000000000,0xff00ff003300ff00,0xff00ff0033000000,0x22220000aaaaaaaa,0x33000000ff00ff00,0xfcfcccccf0f00000,0xccffcccc00ff0000,0xf0f00000fcfccccc,0xff0000ccffcccc,0xf000f000fffff000,0xfffffffffff00000,0xccc0ccc000000000,0xf0000ffff0000,0xfff0fff00000fff0,0xf00ffff00000000,0xcccccccc0c000c00,0xf000000ffff0000,0xf00ff0000000000,0xff00ff00f0000000,0xffff0f0ff0f00000,0xcccccccc0c0c0000,0xf000000ff00ff00,0xf000000ff000000,0x5f5f000055550000,0xf00ff000000ff00,0xffffff0000ff0000,0xcc44cc4444444444,0x88aa88aaaaaaaaaa,0xcc00cc00ff00cc00,0x30303030f0f03030,0xf000f000ff00f000,0x3f3f00003f3f0000,0xc0c00000c0c0000,0xf3f30000f3f30000,0xc0c0c0c00000000,0xffffffff0c0c0c0c,0xc0c0c0c,0xf3f3f3f300000000,0xcc00cc00,0xf0c0f0c0f0c0f0c,0xffffffffcccc0000,0xcccc0000,0xf3f3f0f0f3f3f0f0,0xffffffff33330000,0xccccffff00000000,0xf0f0f0f030303030,0xff00ff00ffccffcc,0xf3f3f3f3f0f0f0f0,0xcc0ccc0ccc0ccc0c,0xc0ccccc0c0ccccc,0xc0c0ccccc0c0cccc,0xf0f0000,0xc0c0c0ccccccccc,0xccccccccc0c0c0c0,0xc0c0c0c0cccccccc,0xffffffff00ff0000,0xccccccccffccffcc,0xcc00cc00cccccccc]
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
def s0_code (_:Nat):Nat×Nat:=(65536,65536)
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x6a6a6a6a6a6a6a6a
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,8,32,64]
def s1_QM:List Nat:=[1,4,16,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 0x1111 0xffff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 2 1 [1]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x3e3e3e3e3e3e3e3e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,16,32]
def s2_QM:List Nat:=[1,64,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 0x1249 0x7fff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 2 1 [1]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0x6e6e6e6e6e6e6e6e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,32,64]
def s3_QM:List Nat:=[1,16,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 0x1249 0x7fff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 2 1 [1]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x3cec3cec3cec3cec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s4_B s1_B s1_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s4_B s2_B s2_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s4_B s3_B s3_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s4_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65540,3)) else (bif bt v 2 then (2,3) else (1,3))) else (bif bt v 1 then (65538,2) else (0,2)))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s4h 14 4 [0x4420ec8054a1d]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T:Nat:=0x2828282828282828
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s5_B s0_B s0_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,32]
def s5_QM:List Nat:=[1,2,4,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 64 65 0xfff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 2 1 [1]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x2c2c2c2c2c2c2c2c
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,32]
def s6_QM:List Nat:=[1,2,16,64,0x80]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 32 0x421 0x7fff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65540,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 2 1 [1]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:Nat:=0x28cc28cc28cc28cc
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s7_B s1_B s1_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[2,3,6,7,11,13],[0,1,4,5,8,9,10,12,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,64,0x80,0x800,0x2000]
def s7_QM:List Nat:=[1,2,16,32,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65540,2)) else (bif bt v 1 then (65538,2) else (0,2)))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_5:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s7h 8 3 [0x584308687]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T:Nat:=0xae00ae00ae00ae0
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s8_B s6_B s6_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[32,64,0x80,0x200,0x800]
def s8_QM:List Nat:=[1,2,4,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65538,4)) else (65544,3)) else (bif bt v 2 then (65537,3) else (1,3))) else (0,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 3 [0x12b411f41e0e11e]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 2 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
def s8_x_3:=toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3:3=s8_d_3.length:=rfl
def s8_d_4:=s8s 4 [0x943fa07c40fd41f]
set_option maxHeartbeats 0 in
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nl:=3) (nx:=s8_x_3) (s8h 14 2 [0x78d2251a]) s8_cfg s8_l_3 s8_n_3 rfl (by decide+kernel)
def s8_x_4:=toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4:4=s8_d_4.length:=rfl
def s8_d_5:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=4) (nx:=s8_x_4) (s8h 8 2 [0x6c073ce]) s8_cfg s8_l_4 s8_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0x2e2e2e2e2e2e2e2e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[2,4,8,32]
def s9_QM:List Nat:=[1,16,64,0x80]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (_:Nat):Nat×Nat:=(65536,65536)
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_2:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_2:LevelN true s9_T 2 s9_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 0 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T:Nat:=0xacacacacacacacac
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
def s10_Z:List SliceD:=[]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=fun _ h=>by cases h
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide+kernel)
def s10_PM:List Nat:=[4,8,32,0x80]
def s10_QM:List Nat:=[1,2,16,64]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 0x1111 0xffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (_:Nat):Nat×Nat:=(65536,65536)
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_2:=s10s 1 [7]
set_option maxHeartbeats 0 in
theorem s10_l_2:LevelN true s10_T 2 s10_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 0 [0]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T:Nat:=0x8b808b808b808b8
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s11_B s9_B s9_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s11_B s10_B s10_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[8,16,32,0x80,0x800]
def s11_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 2 [0x68175931e]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 2 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
def s11_x_3:=toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3:2=s11_d_3.length:=rfl
def s11_d_4:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_4:LevelN true s11_T 4 s11_d_4:=levelStep_fast (nl:=2) (nx:=s11_x_3) (s11h 4 2 [0xca]) s11_cfg s11_l_3 s11_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T:Nat:=0xeacaeacaeacaeaca
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s12_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (_:Nat):Nat×Nat:=(65536,65536)
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 0 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x88ba88ba88ba88ba
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
def s13_Z:List SliceD:=[]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=fun _ h=>by cases h
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s13_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (_:Nat):Nat×Nat:=(65536,65536)
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 0 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0xae0fbc00ae0fbc0
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0x2222000022220000,3,[2,3],false):=mkSlice (w:=17) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0x3030303030303030,4,[0,3,4],false):=mkSlice (w:=4) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s14_B s3_B s3_L (by decide+kernel)
theorem s14_s_4:SliceProp true s14_R s14_T (0xcccc0000cccc0000,4,[0,2,3],false):=mkSlice (w:=18) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_5:SliceProp true s14_R s14_T (0x5555555555555555,5,[2,1,3,4],false):=mkSlice (w:=0) s14_B s11_B s11_L (by decide+kernel)
theorem s14_s_6:SliceProp true s14_R s14_T (0xffff0000ffff,4,[3,2,1,0],false):=mkSlice (w:=0) s14_B s12_B s12_L (by decide+kernel)
theorem s14_s_7:SliceProp true s14_R s14_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_8:SliceProp true s14_R s14_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s14_B s8_B s8_L (by decide+kernel)
theorem s14_s_9:SliceProp true s14_R s14_T (0x555500005555,3,[2,3,1],false):=mkSlice (w:=0) s14_B s10_B s10_L (by decide+kernel)
theorem s14_s_10:SliceProp true s14_R s14_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s14_B s9_B s9_L (by decide+kernel)
theorem s14_s_11:SliceProp true s14_R s14_T (0xff00ff00ff00ff00,4,[4,2,1,0],true):=mkSlice (w:=8) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_12:SliceProp true s14_R s14_T (0x3333333333333333,6,[0,3,2,4],false):=mkSlice (w:=0) s14_B s7_B s7_L (by decide+kernel)
theorem s14_s_13:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,6,[1,3,2,4],false):=mkSlice (w:=1) s14_B s4_B s4_L (by decide+kernel)
theorem s14_s_14:SliceProp true s14_R s14_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s14_B s9_B s9_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0x2222000022220000,3,[2,3],false),(0x3030303030303030,4,[0,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0x5555555555555555,5,[2,1,3,4],false),(0xffff0000ffff,4,[3,2,1,0],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x555500005555,3,[2,3,1],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0x3333333333333333,6,[0,3,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,3,2,4],false),(0x5050505050505050,3,[1,3,4],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
 · exact s14_s_3
 · exact s14_s_4
 · exact s14_s_5
 · exact s14_s_6
 · exact s14_s_7
 · exact s14_s_8
 · exact s14_s_9
 · exact s14_s_10
 · exact s14_s_11
 · exact s14_s_12
 · exact s14_s_13
 · exact s14_s_14
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(8,[(0,2,3)]),(8,[(2,2,3)]),(12,[]),(13,[]),(8,[(3,2,3)]),(8,[(1,2,3)]),(14,[]),(8,[(0,2,3),(3,4,0)]),(8,[(1,2,3),(0,4,0)]),(8,[(2,2,3),(3,2,3)])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[6,7,8,9,11,12,13,14,15,21,22,23,25,27],[0,1,2,3,4,5,10,16,17,18,19,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s14_QM:List Nat:=[1,2,4,8,16,32,0x400,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 22 22 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (74,10) else (73,10)) else (bif bt v 9 then (72,10) else (70,10))) else (bif bt v 8 then (bif bt v 9 then (69,10) else (64,10)) else (bif bt v 9 then (63,10) else (57,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (52,10) else (51,10)) else (bif bt v 9 then (47,10) else (46,10))) else (bif bt v 8 then (bif bt v 9 then (45,10) else (44,10)) else (bif bt v 9 then (41,10) else (34,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (33,10) else (31,10)) else (bif bt v 9 then (30,10) else (29,10))) else (bif bt v 8 then (bif bt v 9 then (26,10) else (23,10)) else (65536,9))) else (bif bt v 7 then (bif bt v 8 then (99,9) else (76,9)) else (bif bt v 8 then (75,9) else (71,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (68,9) else (67,9)) else (bif bt v 8 then (66,9) else (59,9))) else (bif bt v 7 then (bif bt v 8 then (58,9) else (56,9)) else (bif bt v 8 then (37,9) else (25,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (24,9) else (18,9)) else (65542,8)) else (65544,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65541,7) else (19,7)) else (bif bt v 6 then (17,7) else (16,7))) else (bif bt v 5 then (bif bt v 6 then (15,7) else (14,7)) else (13,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (10,6)) else (65540,5)) else (bif bt v 4 then (11,5) else (9,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (8,5) else (7,5)) else (bif bt v 4 then (4,5) else (0,5))) else (bif bt v 3 then (65539,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (6,4) else (5,4)) else (bif bt v 3 then (3,4) else (1,4))) else (bif bt v 2 then (65538,3) else (2,3))))
def s14s:=Packed.states g_in5 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_4:=s14s 8 [0x70970cec384b4b2a3d,0xe12d0c5870e83c0938,0xccf4b824e67a5c29d0,0x14eacb96862]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s14h 1 22 [5]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide+kernel)
def s14_x_4:=toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:8=s14_d_4.length:=rfl
abbrev s14L5:=LevelN true s14_T 5
theorem s14g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 4 22 22 8 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s14_PM s14_QM s14_C16 s14_K16 s14_t.perms s14_x_4 Wp hs=true):s14L5 Wp:=levelStep_fast (nl:=8) (nx:=s14_x_4) hs s14_cfg s14_l_4 s14_n_4 rfl h
def s14d5_0:=s14s 40 [0xf593d664a7c9e7d63f,0xd43ef2dd43ed2e94f9,0x4da9d8bab3a3f59b1f,0x2b3e5e0ef0e12f06ec,0x9fc0384bd50cecb67e,0x12f0af85c93c57c7bc,0x273f32ed45a12ed40e,0x7d4d07a12726fa87c1,0x4de4465e26f1412f13,0xe09387097849c384ba,0xc1270e12e093d40e13,0xc3161c25ca83161c27,0xbd5038741e8fd4384b,0x825d1150384f41c3a0,0x9ea17449c88cba24e2,0x50462cbb5062f41e44,0x2f545a32f1118c5974,0x5433d]
set_option maxHeartbeats 0 in
theorem s14l5_0:s14L5 s14d5_0:=s14g5 (s14h 79 22 [0x2434d54ddbb00d4d66,0x1a57dac3555ee590c7,0xa56e5545cf2e780d45,0x2f657f9e42f928f3c8,0xd689545e073e88684a,0x3b8f76b4b4]) (by decide+kernel)
def s14d5_1:=s14s 17 [0xde57a81725b1b7a85d,0xae53a3ba853a5ba83,0x3dfa0ae25350ba67f5,0xf89b282e4b625328ba,0x485c97429c4a4ba252,0x2f062712785cce2e89,0x4e2b4e5e5a5271]
set_option maxHeartbeats 0 in
theorem s14l5_1:s14L5 s14d5_1:=s14g5 (s14h 30 26 [0xd94a6f86c5ac31803a,0x2987d5af2ebd50074]) (by decide+kernel)
def s14_d_5:=(s14d5_0 ++ s14d5_1)
theorem s14_l_5:s14L5 s14_d_5:=(LevelN_append s14l5_0 s14l5_1)
def s14_x_5:=toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5:57=s14_d_5.length:=by decide+kernel
abbrev s14L6:=LevelN true s14_T 6
theorem s14g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 5 22 22 57 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s14_PM s14_QM s14_C16 s14_K16 s14_t.perms s14_x_5 Wp hs=true):s14L6 Wp:=levelStep_fast (nl:=57) (nx:=s14_x_5) hs s14_cfg s14_l_5 s14_n_5 rfl h
def s14d6_0:=s14s 40 [0x1fad68fd6ac7eb523d,0xf78fcfb47a53e2f29f,0xdd05fa831a5f5af1f9,0xdc97d6cc7eb623f18,0xf01a0bf50017fb0f6a,0xbeb6a3f1bb1f86004,0x2f99d8fcfc47e1df5,0x3df0af93ea0af97ea7,0xbea17aa1f997c30af9,0x8faa07097aa07097c9,0xe893d42e893d42f870,0xa87ea5fa83165d1271,0x97f40fea682dd4d05f,0x2a0a0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s14l6_0:s14L6 s14d6_0:=s14g6 (s14h 449 22 [0x1c2f77bdb0abaf4f85,0x4f85eef7a21599ad5b,0xe1ee9f0bc453c339f1,0x31c29ca95b6c527ca1,0x38e10c6d191f7bcb6b,0xd7c6145e5c4106b210,0x5b3e58233c4b6d2a6a,0x14d9ecfef796d66085,0x99ad9e185dc23a2133,0x952b6d8f4a28cb28a,0x11315311313037d751,0x3cb29eb7d641beeb53,0x73470bd9e2183594e7,0xa1a006566157538063,0xd560254a0394c25280,0xad408caac3caad6735,0xf0a1915150a1af7c20,0x8782156a45dc10142e,0x2947f7a3dc91b5972c,0x2f68acb4325166b75f,0xad4d8fdad12216b59b,0x1b5a23c794478428b5,0x7c216e335bf168dbb7,0x6f7ed978dbb7187e57,0xa033fa1b76e31b76e3,0xdd57e5fa7f5bdebbb8,0xb1f941b6c0d6a21036,0xfde3b942d2bc5ca86d,0xaf1681fc012219024,0x206fbf6b45577297df,0x7913385007f6dbf8fd,0xe3b811934f168139ac,0x1dd8feeb]) (by decide+kernel)
def s14d6_1:=s14s 40 [0xc88c7f5088cbe2823f,0xf86a85f7d50be22a16,0xc5f0851ef41f540d52,0xadbe82f9417941f880,0x3f2a1d05f5b91fd41f,0x82fbed05f95a0b6542,0x6a97c34a2f9a08fc36,0xf2f99f8fccfdf17e50,0xb1e867c4f1ef1fbe1e,0xa43174d0c7e7ee3f5b,0x9c317c34e2e8948f44,0xd52785c8fc305c97c2,0xe21aa5f3450d52f860,4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s14l6_1:s14L6 s14d6_1:=s14g6 (s14h 414 43 [0x7774385757730c7523,0xde01b97c63dee2fc3f,0x3c24bf7238aa083ef8,0xbe104b601a97dbdf77,0x1e7b151b573b780104,0xf3d8f795464bfbbf87,0xc9f0a5519179fc7172,0x6bae4f859974f2e9e3,0xd35c27c2f787a906c8,0xebabcfb27c2cf57afd,0xcd6295f25697846896,0x33ed6d8418980bec09,0x6c70aea28312df67dd,0x45bc0c9ac7e1c7efb9,0x7dfe7ddf723964f9ce,0xf6b2f3c5e7bd8512dd,0xdc5fb9a3ec3e01ffdd,0xe6ef96c8a7539b4dbb,0xee89aeb8139af33135,0xd65e7ba0115506aa69,0xaa455aac7ddbfaff1d,0x57c3a739e1ddd9ebff,0xe1460fb0aba97e7c2f,0xbddffbfe507dcb0bee,0xb6fdf72ab59e96e4a6,0x1f1c70ba56ff0953fd,0xde1e783ffd25dd25dd,0x85506aa69e8ffffde1,0xe7f7ee38c6307af5fb,0xdd9e09d4fcb631f707,0x1927fb877d]) (by decide+kernel)
def s14d6_2:=s14s 1 [0x4e23f]
set_option maxHeartbeats 0 in
theorem s14l6_2:s14L6 s14d6_2:=s14g6 (s14h 24 77 [0xec4f72d8a22616a1a6,0x3b4ff74e6b]) (by decide+kernel)
def s14_d_6:=(s14d6_0 ++ (s14d6_1 ++ s14d6_2))
theorem s14_l_6:s14L6 s14_d_6:=(LevelN_append s14l6_0 (LevelN_append s14l6_1 s14l6_2))
def s14_x_6:=toC16 s14_d_6
set_option maxHeartbeats 0 in
theorem s14_n_6:81=s14_d_6.length:=by decide+kernel
def s14_d_7:=s14s 19 [0x1fae08fd6fc7eb7a3f,0x7e607e007e3723f18d,0xf8af8ff80fc3bc7e78,0xe1fca1fe81f881fd41,0x1aa3f0c3f0a91fb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s14_l_7:LevelN true s14_T 7 s14_d_7:=levelStep_fast (nl:=81) (nx:=s14_x_6) (s14h 668 22 [0x3e14a37c2662266a85,0x3335accd6b3542aea3,0xa32219cf855b4c6c9,0x77ab61961181384027,0x3221afe14a36428f5b,0xa1696cb274eb61a28c,0x8c1339465e71692969,0x10da2d159515042e73,0xa5b2c4534318644319,0x339c6399c5a4a5a685,0x3221b6731594b610a1,0x52d964e1084e14c886,0xb47e1146984cc44cd2,0xec15593e157d109d68,0x540aa02aaa16654640,0x4f94ba9c052a33e15e,0x50128684e62b2a713b,0x3cac81a91329e54009,0x5436d8844e52969e25,0xe7c2aa22aa9291328e,0xc2b2afa213a3c1b6c6,0x3f6dbe31a3d8738b5a,0x71007d0c97bec827b4,0xf9ff7d84fc47e1050a,0x37ebc401ebec7c811,0xe51a351a3df623bec4,0x77817b8c025027a85c,0xc0ef5607813af5c457,0xdfaf02a74d80c2b6b4,0x9cddf3851eb1c67204,0xed8e3896c61471e5ed,0x16638e2071c7ac1bf5,0xf7a9f0a224bc88f97e,0xac36b5b96425cb8ac1,0xd40ad64b3d921b4631,0x3d2fe7b3515008022a,0xdc5be40f4ff0f2c9fd,0xe100c42afa3c17d911,0x9d2fcf85e803204604,0x432261913710c86b20,0x6a4552a92fad93c886,0xe7b352a956a9c4887d,0x3c3eef1c3c0a14feaf,0xcf94e89cecf7efee45,0x29fe225d48986b26e,0xc64321acbb9f5f478e,0xe73f7afa11b2a8c29c,0x2773e13a493]) s14_cfg s14_l_6 s14_n_6 rfl (by decide+kernel)
def s14_x_7:=toC16 s14_d_7
set_option maxHeartbeats 0 in
theorem s14_n_7:19=s14_d_7.length:=rfl
def s14_d_8:=s14s 1 [31]
set_option maxHeartbeats 0 in
theorem s14_l_8:LevelN true s14_T 8 s14_d_8:=levelStep_fast (nl:=19) (nx:=s14_x_7) (s14h 36 22 [0x39c738e71ce29c73a7,0xa9c538a714e29f3f7a,0xf7a3fbd1e3c7f7]) s14_cfg s14_l_7 s14_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 9 := lowSearch s14_B s14_l_8 (by decide +kernel)

def s15_T:Nat:=0xefa0efa0efa0efa
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s15_B s2_B s2_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s15_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s15h 2 1 [0xc1]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T:Nat:=0xaf80af80af80af8
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s16_B s6_B s6_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[8,16,32,64,0x80,0x200,0x800]
def s16_QM:List Nat:=[1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_4:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s16h 2 1 [0xc1]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T:Nat:=0x8f008f008f008f0
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s17_B s6_B s6_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[16,32,64,0x80,0x800]
def s17_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_4:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s17h 2 1 [0x201]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T:Nat:=0xaea0aea0aea0aea
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
def s18_Z:List SliceD:=[]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=fun _ h=>by cases h
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s18_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (_:Nat):Nat×Nat:=(65536,65536)
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 0 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0xa8efa000a8efa0
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,12,14),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x808080808080808,3,[3,4],false):=mkSlice (w:=3) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xffff0000ffff,4,[3,0,2,1],false):=mkSlice (w:=0) s19_B s12_B s12_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s19_B s6_B s6_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false):=mkSlice (w:=0) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,5,[2,1,3,4],false):=mkSlice (w:=1) s19_B s15_B s15_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s19_B s11_B s11_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0x333300003333,3,[0,3,2],false):=mkSlice (w:=0) s19_B s10_B s10_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false):=mkSlice (w:=6) s19_B s9_B s9_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x808080808080808,3,[3,4],false),(0xffff0000ffff,4,[3,0,2,1],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[2,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x333300003333,3,[0,3,2],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
 · exact s19_s_4
 · exact s19_s_5
 · exact s19_s_6
 · exact s19_s_7
 · exact s19_s_8
 · exact s19_s_9
 · exact s19_s_10
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(6,[(2,2,3)]),(10,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[5,7,8,9,10,11,13,14,15,19,21,23],[0,1,2,3,4,6,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[32,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def s19_QM:List Nat:=[1,2,4,8,16,64,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 12 12 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (52,7) else (21,7)) else (bif bt v 6 then (17,7) else (13,7))) else (bif bt v 5 then (12,6) else (9,6))) else (bif bt v 4 then (65544,5) else (65542,5))) else (bif bt v 3 then (bif bt v 4 then (65541,5) else (65540,5)) else (bif bt v 4 then (65539,5) else (10,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (7,5) else (3,5)) else (65538,4)) else (bif bt v 3 then (8,4) else (6,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (5,4) else (4,4)) else (bif bt v 3 then (2,4) else (0,4))) else (bif bt v 2 then (65537,3) else (1,3))))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 6 [0xe44ac894cc68e7f259,0x39a489593831a49386,0xb862f3fb12b2]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 12 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide+kernel)
def s19_x_4:=toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4:6=s19_d_4.length:=rfl
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 12 12 6 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nl:=6) (nx:=s19_x_4) hs s19_cfg s19_l_4 s19_n_4 rfl h
def s19d5_0:=s19s 40 [0x6c634fe4ba31a3725e,0xeb8a3f3471d9a38c69,0x12b2b8de8c695d71c7,0x1297972c7eb923f18d,0x2256571bd1b92b8dc9,0x12b278df8fc5847e37,0x47eb9e3f5cd2252e80,0x89591293c311293d74,0x8f975c7ebaa3e5d31f,0x34b12b279a586279a4,0x1f9fb8fcfec7ebb23f,0xf8ff47e1522564f343,0x189e2563f0a71d9fe8,0xe8deaee97576c7e37a,0x1bd5df2]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 54 12 [0xf0321a865af229332,0x911f1f774749e789f1,0x2210db54186d9ba3bb,0x8e6740]) (by decide+kernel)
def s19d5_1:=s19s 5 [0xde8fd7847e37a2564f,0xbc63f0d512b278]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 7 17 [0x3324463]) (by decide+kernel)
def s19_d_5:=(s19d5_0 ++ s19d5_1)
theorem s19_l_5:s19L5 s19_d_5:=(LevelN_append s19l5_0 s19l5_1)
def s19_x_5:=toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5:45=s19_d_5.length:=by decide+kernel
def s19_d_6:=s19s 12 [0x28fc00fc6e47e31a3f,0x23f34b1fca1f881f91,0xf8958fc6f47e187e15,0xd51]
set_option maxHeartbeats 0 in
theorem s19_l_6:LevelN true s19_T 6 s19_d_6:=levelStep_fast (nl:=45) (nx:=s19_x_5) (s19h 234 12 [0xb85c0ab65461182a7c,0xd7d7ac85c3295f7ebf,0x7cfb26055b0408a425,0xe11b9f47f2fada2316,0xd02b6a509b2ea94af3,0x54a69d097397382946,0xa4346a52a6d6aa9b4,0x4e8d499a554bce96d4,0xbdb0209c3840ccb12a,0x13ba60d052fa3deccf,0x83cffa1939e3cc4020,0xaee6203dd351149191,0x9fc06aa619919dd7ff,0xc81c632c73673c7467,0xb61aa817b3b809fc5e,0xed60]) s19_cfg s19_l_5 s19_n_5 rfl (by decide+kernel)
def s19_x_6:=toC16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6:12=s19_d_6.length:=rfl
def s19_d_7:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nl:=12) (nx:=s19_x_6) (s19h 29 12 [0x9191910529d3a74352,0x25eed1a34221]) s19_cfg s19_l_6 s19_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T:Nat:=0xa8cc0000a8cc00
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,18,19),(1,8,10),(2,17,21),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false):=mkSlice (w:=1) s20_B s8_B s8_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[10,11,14,15,19,21,23],[0,1,2,3,4,5,6,7,8,9,12,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[0x400,0x800,0x4000,0x8000,0x80000,0x200000,0x800000]
def s20_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0x1ffffff 7 25 0x2000000 (ofL [0x4000002000001,0x10000008000,0x40000020]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_6:=s20s 1 [31]
set_option maxHeartbeats 0 in
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s20h 4 1 [0x97bc1]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T:Nat:=0x8888bafa8888bafa
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true):=mkSlice (w:=4) s21_B s18_B s18_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s21_B s13_B s13_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,15,19,23,27,31],[0,2,8,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s21_QM:List Nat:=[1,4,0x100,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 2 2 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65539,3)) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 2 [0x17944e20233]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 2 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
def s21_x_3:=toC16 s21_d_3
set_option maxHeartbeats 0 in
theorem s21_n_3:2=s21_d_3.length:=rfl
def s21_d_4:=s21s 5 [0x58ee00dd7a46ebce3b,0x12b1baf]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=2) (nx:=s21_x_3) (s21h 1 2 [7]) s21_cfg s21_l_3 s21_n_3 rfl (by decide+kernel)
def s21_x_4:=toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4:5=s21_d_4.length:=rfl
def s21_d_5:=s21s 1 [31]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=5) (nx:=s21_x_4) (s21h 10 2 [0x1965e4]) s21_cfg s21_l_4 s21_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T:Nat:=0xeaaac0aaeaaac0aa
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,10,14),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s22_B s12_B s12_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,7,14,15,17,19,21,23,25,27,29,30,31],[0,2,4,6,8,9,10,11,12,13,16,18,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,32,0x80,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s22_QM:List Nat:=[1,4,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (_:Nat):Nat×Nat:=(65541,65541)
def s22s:=Packed.states g_in5 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [31]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 1 1 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T:Nat:=0x2cec2cec2cec2cec
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s23_B s6_B s6_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000]
def s23_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 2 1 [0xc1]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T:Nat:=0xac00ac00ac00ac0
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s24_B s6_B s6_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[64,0x80,0x200,0x800]
def s24_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65538,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s24h 2 1 [0xc1]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T:Nat:=0x88f088f088f088f0
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s25_B s10_B s10_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s25_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (_:Nat):Nat×Nat:=(65541,65541)
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 1 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def stop_T:Nat:=0xefcccfa8a00000
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,20,21),(1,25,27),(2,17,21),(3,19,27),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0x8000800080008000,3,[4,5],false):=mkSlice (w:=15) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x808000008080000,3,[3,5],false):=mkSlice (w:=19) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x8888000088880000,4,[2,3,5],false):=mkSlice (w:=19) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0xc0c00000c0c0000,4,[0,5,3],false):=mkSlice (w:=18) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x3333000033330000,5,[0,2,5,3],false):=mkSlice (w:=16) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,5,4],false):=mkSlice (w:=10) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x33000000330000,3,[0,5,2],false):=mkSlice (w:=16) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,6,[1,2,4,5],false):=mkSlice (w:=9) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xf000f000f000f000,5,[0,1,5,4],false):=mkSlice (w:=12) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xff000000ff0000,4,[5,0,2,1],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xffffffff00000000,6,[3,4,2,0,1],true):=mkSlice (w:=32) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0x800080008000800,3,[4,5],false):=mkSlice (w:=11) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[1,5,3],false):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0x8888888888888888,6,[2,5,4,3],false):=mkSlice (w:=3) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[1,0,4,3],false):=mkSlice (w:=36) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xa000a000a000a000,4,[1,4,5],false):=mkSlice (w:=13) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0x2222222222222222,5,[4,2,5,3],false):=mkSlice (w:=1) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[1,5,4,3],false):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,5,[1,4,5,3],false):=mkSlice (w:=5) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xa000a000a000a00,4,[1,4,5],false):=mkSlice (w:=9) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xff00ff00ff00ff,5,[5,0,4,2,1],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0x33003300330033,4,[0,4,5,2],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,5,[0,5,4,3],false):=mkSlice (w:=6) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0x22002200220022,3,[4,5,2],false):=mkSlice (w:=1) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[5,4,2,1],false):=mkSlice (w:=1) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[0,1,5,3],false):=mkSlice (w:=20) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xc0c00000c0c00000,3,[0,5,3],false):=mkSlice (w:=22) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,1,2,5,3],false):=mkSlice (w:=16) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x2222000022220000,3,[2,5,3],false):=mkSlice (w:=17) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[1,4,3],false):=mkSlice (w:=37) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0x808080808080808,4,[5,3,4],false):=mkSlice (w:=3) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,9,[1,2,4,5,3],false):=mkSlice (w:=1) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[0,1,2,5,4],false):=mkSlice (w:=8) stop_B s20_B s20_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x8000800080008000,3,[4,5],false),(0x808000008080000,3,[3,5],false),(0x8888000088880000,4,[2,3,5],false),(0xc0c00000c0c0000,4,[0,5,3],false),(0x3333000033330000,5,[0,2,5,3],false),(0xc000c000c000c00,4,[0,5,4],false),(0x33000000330000,3,[0,5,2],false),(0xaa00aa00aa00aa00,6,[1,2,4,5],false),(0xf000f000f000f000,5,[0,1,5,4],false),(0xff000000ff0000,4,[5,0,2,1],false),(0xffffffff00000000,6,[3,4,2,0,1],true),(0x800080008000800,3,[4,5],false),(0xa0a00000a0a0000,4,[1,5,3],false),(0x8888888888888888,6,[2,5,4,3],false),(0xf0f0f0f000000000,4,[1,0,4,3],false),(0xa000a000a000a000,4,[1,4,5],false),(0x2222222222222222,5,[4,2,5,3],false),(0xa0a0a0a0a0a0a0a,6,[1,5,4,3],false),(0xa0a0a0a0a0a0a0a0,5,[1,4,5,3],false),(0xa000a000a000a00,4,[1,4,5],false),(0xff00ff00ff00ff,5,[5,0,4,2,1],false),(0x33003300330033,4,[0,4,5,2],false),(0xc0c0c0c0c0c0c0c0,5,[0,5,4,3],false),(0x22002200220022,3,[4,5,2],false),(0xaa00aa00aa00aa,4,[5,4,2,1],false),(0xf0f00000f0f00000,4,[0,1,5,3],false),(0xc0c00000c0c00000,3,[0,5,3],false),(0xffff0000ffff0000,8,[0,1,2,5,3],false),(0x2222000022220000,3,[2,5,3],false),(0xa0a0a0a000000000,3,[1,4,3],false),(0x808080808080808,4,[5,3,4],false),(0xaaaaaaaaaaaaaaaa,9,[1,2,4,5,3],false),(0xff00ff00ff00ff00,7,[0,1,2,5,4],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(7,[(0,2,3)]),(21,[]),(22,[]),(23,[]),(24,[]),(10,[(0,1,3)]),(7,[(2,2,3)]),(25,[]),(26,[]),(27,[(0,3,4)]),(28,[]),(29,[]),(27,[]),(27,[(2,3,4)]),(27,[(3,2,3)]),(27,[(3,3,4)]),(7,[(3,2,3)]),(30,[]),(27,[(0,3,4),(1,5,2)]),(27,[(0,3,4),(3,5,0)]),(27,[(1,3,4)]),(27,[(1,2,4)]),(27,[(3,2,4)]),(27,[(1,2,3)]),(27,[(3,2,3),(3,5,0)]),(31,[(0,2,3),(0,5,4)]),(16,[(2,2,3)]),(4,[(0,0,1)]),(10,[(3,0,3)]),(4,[(2,2,3)]),(31,[(0,3,4),(1,5,1)]),(10,[(3,0,2)]),(27,[(1,2,4),(0,5,3)]),(27,[(0,3,4),(1,2,4)]),(10,[(2,3,4)]),(7,[(0,2,3),(3,4,0)]),(10,[(2,2,4)]),(7,[(1,2,3)]),(31,[(0,2,3),(2,2,3)]),(31,[(0,2,4),(3,5,3)]),(31,[(3,3,4),(3,5,2)]),(31,[(0,3,4),(3,5,2)]),(31,[(0,3,4)]),(31,[(0,2,3),(3,5,4)]),(31,[(2,2,3),(3,5,4)]),(31,[(0,2,4),(1,5,3)]),(31,[(0,2,3)]),(31,[(2,2,3)]),(31,[(1,1,3),(0,5,2)]),(31,[(0,3,4),(3,5,1)]),(31,[(0,2,4)]),(31,[(0,2,3),(1,5,1)]),(27,[(1,2,4),(0,5,0)]),(31,[(3,1,3),(3,5,2)]),(31,[(0,0,4),(1,5,1),(0,4,3)]),(31,[(0,0,3),(3,5,4)]),(31,[(0,2,3),(0,5,0)]),(31,[(3,1,3)]),(31,[(0,0,3)]),(31,[(2,0,3),(3,5,4)]),(31,[(0,0,4),(1,5,1)]),(31,[(0,0,3),(1,5,1)]),(27,[(3,2,4),(3,5,3)]),(31,[(0,0,2)]),(31,[(0,3,4),(0,2,4)]),(31,[(0,4,2),(0,4,3),(1,1,6)]),(31,[(0,2,3),(2,5,1)]),(31,[(2,0,3),(3,5,2)]),(31,[(0,3,4),(0,0,4)]),(31,[(0,0,4)]),(31,[(3,3,4)]),(31,[(1,1,3)]),(31,[(2,0,1)]),(31,[(3,1,4)]),(31,[(0,2,3),(0,4,5),(3,6,3)]),(31,[]),(27,[(2,3,4),(3,2,4)]),(27,[(2,3,4),(3,3,4)]),(31,[(0,3,4),(3,3,4)]),(31,[(2,2,3),(0,5,4)]),(31,[(2,0,3)]),(31,[(0,2,3),(3,5,0)]),(31,[(3,1,2)]),(31,[(3,1,4),(0,2,4)]),(27,[(1,2,4),(2,5,3)]),(31,[(0,0,3),(3,5,2)]),(31,[(0,3,4),(3,1,4)]),(27,[(0,3,4),(1,3,4)]),(31,[(2,2,3),(3,5,0)]),(27,[(1,3,4),(2,3,4)]),(27,[(2,0,3)]),(31,[(0,2,3),(0,4,5),(2,0,6)]),(7,[(2,2,3),(3,2,3)]),(16,[(0,0,1)]),(10,[(0,1,3),(3,5,2)]),(27,[(0,0,3),(1,5,2)]),(31,[(0,3,4),(2,2,3)]),(27,[(1,2,4),(0,0,5),(0,4,3)]),(27,[(0,0,3)]),(31,[(0,0,3),(2,2,3)]),(27,[(0,0,4),(3,5,3)]),(31,[(0,2,3),(0,4,5),(1,1,6)]),(27,[(0,0,4)]),(31,[(3,1,3),(0,2,3)]),(31,[(0,0,3),(0,2,3)]),(31,[(0,3,4),(0,2,3)]),(27,[(0,0,4),(1,5,3)]),(27,[(0,4,3),(1,4,3),(3,5,6)]),(10,[(0,1,3),(1,5,4)]),(27,[(2,0,4),(1,5,3)]),(27,[(1,2,4),(2,3,4)]),(31,[(0,3,4),(1,5,2)]),(27,[(2,0,4),(3,5,3)]),(31,[(1,1,3),(0,2,3)]),(31,[(0,0,4),(0,2,3)]),(27,[(2,3,4),(2,0,3)]),(27,[(2,0,4)]),(31,[(3,1,4),(0,2,3)]),(31,[(0,2,3),(3,3,4)]),(27,[(3,2,3),(1,5,4)]),(31,[(0,2,3),(2,0,3)]),(31,[(0,4,3),(3,5,2),(0,2,3)]),(31,[(0,0,4),(2,2,3)]),(31,[(0,4,3),(1,1,5),(3,5,2)]),(27,[(3,2,4),(1,5,3)]),(31,[(0,2,3),(3,1,5),(3,6,0)]),(27,[(0,0,3),(3,5,1)]),(31,[(0,0,4),(1,5,1),(0,2,3)]),(31,[(0,4,3),(1,1,5),(0,2,3)]),(31,[(0,4,3),(2,1,5),(3,5,2)]),(31,[(0,2,4),(2,2,3)]),(27,[(0,0,3),(3,5,1),(1,5,2)]),(31,[(0,0,3),(1,5,1),(0,2,3)]),(31,[(3,1,4),(0,4,2),(3,6,3)]),(31,[(0,2,3),(0,0,5),(1,6,1)]),(31,[(0,0,3),(3,5,4),(3,6,2)]),(27,[(0,0,3),(2,3,4)]),(31,[(3,1,3),(3,5,2),(0,2,3)]),(27,[(0,3,4),(2,0,4)]),(31,[(2,2,3),(0,4,2),(3,6,3)]),(31,[(2,0,3),(3,5,4),(3,6,2)]),(27,[(3,3,4),(3,5,0)]),(27,[(2,3,4),(0,0,4)]),(31,[(0,2,3),(3,5,0),(1,5,1)]),(31,[(0,2,3),(1,5,0)]),(31,[(0,4,3),(1,2,5),(1,1,5)]),(27,[(1,2,3),(2,5,4)]),(27,[(2,0,4),(2,0,3)]),(31,[(0,2,3),(3,5,1)]),(31,[(0,4,3),(3,5,4),(3,6,2)]),(27,[(0,0,3),(1,5,4)]),(27,[(2,0,3),(0,0,3)]),(27,[(1,3,4),(0,5,0)]),(31,[(0,2,4),(0,2,3)]),(27,[(2,3,4),(3,5,0)]),(27,[(0,0,3),(2,5,4)]),(32,[(1,3,4),(0,5,1)]),(31,[(2,4,3),(3,5,2),(1,6,0)]),(31,[(0,2,3),(1,5,0),(1,5,1)]),(31,[(0,0,4),(1,5,1),(0,2,3),(2,6,7)]),(31,[(0,2,3),(3,5,0),(3,5,1)]),(27,[(0,0,3),(1,3,4)]),(31,[(0,0,3),(3,5,2),(0,2,3)]),(27,[(1,3,4),(2,0,3)]),(27,[(2,3,4),(2,0,4)]),(27,[(2,0,3),(2,5,4)]),(31,[(1,1,3),(0,2,5),(3,6,0)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[21,23,27,29,31,32,33,34,35,38,39,42,43,46,47,48,49,50,51,53,54,55],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,25,26,28,30,36,37,40,41,44,45,52,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x200000,0x800000,0x8000000,0x20000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x4000000000,0x8000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x10000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 188 188 0x3ffffffffff 22 42 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (872,12) else (871,12)) else (bif bt v 11 then (825,12) else (788,12))) else (bif bt v 10 then (bif bt v 11 then (716,12) else (645,12)) else (bif bt v 11 then (621,12) else (593,12)))) else (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (577,12) else (532,12)) else (bif bt v 11 then (243,12) else (129,12))) else (bif bt v 10 then (bif bt v 11 then (128,12) else (121,12)) else (bif bt v 11 then (118,12) else (115,12))))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (113,12) else (111,12)) else (bif bt v 11 then (110,12) else (108,12))) else (bif bt v 10 then (bif bt v 11 then (105,12) else (102,12)) else (bif bt v 11 then (95,12) else (87,12)))) else (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (83,12) else (77,12)) else (bif bt v 11 then (73,12) else (70,12))) else (bif bt v 10 then (bif bt v 11 then (68,12) else (63,12)) else (bif bt v 11 then (62,12) else (61,12)))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (60,12) else (51,12)) else (98,11)) else (bif bt v 10 then (97,11) else (72,11))) else (bif bt v 9 then (bif bt v 10 then (53,11) else (48,11)) else (58,10))) else (bif bt v 8 then (bif bt v 9 then (57,10) else (56,10)) else (bif bt v 9 then (55,10) else (54,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (52,10) else (50,10)) else (bif bt v 9 then (49,10) else (47,10))) else (bif bt v 8 then (bif bt v 9 then (46,10) else (45,10)) else (bif bt v 9 then (44,10) else (43,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (42,10) else (41,10)) else (40,9)) else (bif bt v 8 then (39,9) else (38,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (36,9) else (35,9)) else (bif bt v 8 then (34,9) else (32,9))) else (bif bt v 7 then (bif bt v 8 then (31,9) else (30,9)) else (bif bt v 8 then (29,9) else (24,9)))) else (bif bt v 6 then (bif bt v 7 then (37,8) else (33,8)) else (bif bt v 7 then (28,8) else (25,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (17,8) else (16,8)) else (bif bt v 7 then (13,8) else (11,8))) else (bif bt v 6 then (65544,7) else (27,7))) else (bif bt v 5 then (bif bt v 6 then (26,7) else (23,7)) else (bif bt v 6 then (22,7) else (21,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (19,7) else (18,7)) else (65542,6)) else (bif bt v 5 then (65541,6) else (20,6))) else (bif bt v 4 then (bif bt v 5 then (15,6) else (14,6)) else (bif bt v 5 then (12,6) else (10,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (6,6) else (1,6)) else (65543,5)) else (bif bt v 4 then (65540,5) else (65539,5))) else (bif bt v 3 then (bif bt v 4 then (65537,5) else (9,5)) else (bif bt v 4 then (8,5) else (7,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (5,5) else (0,5)) else (4,4)) else (bif bt v 3 then (3,4) else (2,4))) else (bif bt v 2 then (65538,3) else (65536,3))))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 5 [0x7fe70080d3145900,0xbb43c7006bc1227008,0xf5bc1227006]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 188 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:5=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 188 188 5 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=5) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 40 [0x76007c4e40400d34e4,0x834cb2405460051c41,0xa601200d31458cc101,0x2b0406980149008201,0x40845c4100081003ff,0x48021801c422fa8300,0x8d828b20454a1b61c,0x65e9201f30080674,0x845163283045163309,0x1401c80028710a4202,0x1422902c00191d0190,0x28c600142c8e8001e2,0x1539c4297b48e0069e,0x1865e482f048970480,0x85e388406bd392010,0xc81b378ac117851c42,0x5497080e18a6057a71,0x914817000913a0c1,0xce21000508ca0418c0,0x4ac1055a00e21000aa,0x102]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 10 188 [0x8571e46b0ac6bc8579,21]) (by decide+kernel)
def stopd4_1:=stops 40 [0x83c008805588200102,0xc382740460f0021009,0x5c01e481a1ea074003,0x8e09540bf0e19c4203,0x9700721138200720e1,0x600ac1030028e20d90,0x8343885442ec01c881,0x81aed0a604d191c848,0x418d4c01c86a21801c,0x20ac401c42001579c,0x93002920104024c024,0x324072001428663080,0xa19c4200043b24804,0x80e210566005241c80,0xce22456a00e21020a,0xb31840044c92024005,0xe21c71c52b000a11,0x72ce2c8c8ac24392,0x132c8e42445200e224,0x91597000265034e400,72]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 2 191 [0xb9]) (by decide+kernel)
def stopd4_2:=stops 27 [0x3780913c024503cb8,0xe0911cd3a17048b63a,0xebc12274065c12270a,0x51979205c1ea12270a,0xe9c90143055274080f,0xd388415bde388407ad,0x200983c0c744045e22,0xe023a31e590260f072,0xc25047471c41afd0f1,0x93a1045a1545035cf1,0x826747e4132b1a1e2b,0xa0a9e057682a5c30fc,0xc901a8867c7084b95d,0x33e35338433e0858]
set_option maxHeartbeats 0 in
theorem stopl4_2:stopL4 stopd4_2:=stopg4 (stoph 8 190 [0x3003a060003000579,0xb9]) (by decide+kernel)
def stop_d_4:=(stopd4_0 ++ (stopd4_1 ++ stopd4_2))
theorem stop_l_4:stopL4 stop_d_4:=(LevelN_append stopl4_0 (LevelN_append stopl4_1 stopl4_2))
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:107=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 188 188 107 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=107) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x730ec58f8ec82e58ec,0x2c76761458ce1f12c5,0xb004c1808f803e3b50,0x4d2b0230ec012804c3,0xa012411f0ad0076003,0x13988fa8009402ec15,0x6355007620ca80076,0xfaf60076043550076,0x88f803b02ec3760092,0x1b0075001f1907606d,0x140ec084e600ea2734,0xe00519c017bcae11f0,0xa3573397c4015c23,0x6801f13b030034d3b0,0x4007c4e65f3005705,0x3b17dc015c017d4ae,0x3a831518038835fb0,0x6338af400a39821518,0x58ec0e30b12b821179,0xcf1458ce0cf9c]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 36 188 [0x7ed94fc82b73b2eee6,0xfb38899ccebb1c615a,0x2b4e535efa11ceba9]) (by decide+kernel)
def stopd5_1:=stops 40 [0x33e72481b20033cec,0x28ea2bf0028ea040,0xd64ce0c00d64e62c1,0x6200e62310028e6080,0x519c6b600519c1024,0xf9cca107401d84660,0x63e038c34cb1d81802,0x63b03069963b040699,0x602030698048020699,0x101a60128100834c02,0x9801476100d3007604,0x9a02f01060d3009206,0x98074765a0d3007606,0x2c51473002c3147606,0x10044845c406009100,0x17422fa801b422e20,0x19c22e10400429004,0x9e1170418020c22e40,0x599c22e01d19c22e80,0x599c1042cb19c13208,0x4180085a0c40008]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 38 188 [0x4060002fc017e1b3af,0x608aaab80bf11d5c,0x186080c111818200c2,0x3aeb80c20060003040,0x4018800c6006280310,0x18800c40eba0630031,0]) (by decide+kernel)
def stopd5_2:=stops 40 [0x9d68008599c216809e,0x742e613619c0042dd1,0x90ae421d85d0e78519,0x97617421a1b61cc1c7,0xc1458ce101b616488a,0x1b0524420800d8916,0x73f2175a8300d89108,0x20e7803a830e7803a8,0x48461801cc036323b0,0x521f70075120c03624,0x146ba670fb801467,0x10001ba91044250067,0x6ea4420006e8a4884,0x28e6001bac8ecd4180,0xea35f0028ce2c700,0x6cce1f90028cea43f2,0x9a905184d9d42e6102,0x4d8a2c670868609b3,0x213860073521cf0075,0x8009b3a89060013691,70]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 28 199 [0x585715e4a2b0af3997,0x74719d655856d5a56f,0x131fbf972c7eb92e]) (by decide+kernel)
def stopd5_3:=stops 40 [0x5d43dcce086c200ea,0x5f939838c00ba99c0,0x801cd085dc30041830,0x1221770c00520cbf61,0x1f30c00e21f31770c0,0x7cc01d43e66c600ea,0x3a963b05dc02019d81,0x50092042752c760719,0x670528414533820223,0x5e041452c670414540,0x80ae0828fe8e600bfa,0xa54003b17fc015c1c6,0x1b29000731b2a02d90,0x120b3f479300820073,0x48800f49105990f473,0x600c06570200cbd248,0x21fb0028ea0d701e8e,0xfd801491420c3f6012,0xc00a33801648a3a830,0xe88041874400a338d9,0xc3a200520d0830]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 23 201 [0xfbafcfd60ba1595663,0xf425e93057aff739]) (by decide+kernel)
def stopd5_4:=stops 40 [0xc18258ecc018258f8,0xc14258ea0a1c458f8,0xceac01625d2a1458ce,0xee94600188f8c0010a,0x4bc0c1405e600c1001,0x93b030401659d80181,0x60c1001e2920608036,0x54290c0c10059a760,0x1476100c100760608,0x3b01060c100920608,0xd28c0a00624a2d0608,0xa1c459e94600188b3,0x624a30000f7c49400,0x2d0188ecc988bc0d80,0x38928001ee14389284,0xb08dc300c492060014,0xb10c40623e10bc0623,0x4860fee22f0dac0623,0x622f10140178015621,0x40188ec1018062491a,0x2900c4761]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 17 203 [0x435a7e4359105635d7,0x20af215965c]) (by decide+kernel)
def stopd5_5:=stops 40 [0x818062389200c428ec,0x41020311d81860311d,0x59d58001689f181017,0xea0d800078a4580016,0xbac000b34eac0010cc,0xa7c6000a85215807f4,0x9460095007560006d,0x1d41b78001d5806280,0x91600028ea21800,0x4280bab58001d40836,0xb0a13a800509689f01,0x8522006d214275002c,0xb34284ea0c003c42,0x284ea00a82845214,0x285220014228ea20,0x5a2765a0014275020c,0xa8520c0181cb6001ee,0x20c6d6003c4e623700,0x6001e228e600a83c45,0xfeb04978102003c4e,0x3fac165d]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 16 207 [0x6159d695c798e3c963,0x746bcd6bcc]) (by decide+kernel)
def stopd5_6:=stops 40 [0x93380306974187f4ae,0xa41830034f39802a23,0x2b802a942906100150,0x146721aaa146730780,0x51d84830054912a1d3,0xec0c3aa00e2483aa00,0x83aa00e2181023aa00,0x32228ec2000644ec0,0x91405e020c00645240,0x32600ea00322e8ec1,0xc32601221930028ea2,0x9300e8ea193405d020,0x32a28ea2000654ea1,0x95405d020c00655220,0xc00b4cae0032ae8ea1,0x40801539cc28e0051c,0xc010dce60a52418024,0xa50880ce4390c00e60,0x8100730528424010a0,0x85041470071061470,0x2942720]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 30 210 [0xfd7b471faec8579226,0xe5b3d7ebf6bd7ebdda,0x1679f5615b9de]) (by decide+kernel)
def stopd5_7:=stops 40 [0x8c2200ce0800b4cce,0xc8ec01d41c687600ea,0xcb1d84761801648838,0xc01d44761801c40184,0x8680398435a16c108e,0x4e16418224516338a0,0x4b19c1c6c001d41822,0x801cc1c79801d4008e,0x2c83080028b20c54a1,0x9163b0030a95c0250a,0xb4c519c00b4cb19c01,0xc00b244290f4b19c00,0x11291071920075120,0x894282044a03389060,0x2820e984499c109000,0x5e451cc139000894,0x76061978ec1032f1f0,0xaf1e42035e38820cbc,0x35e9c76041178ea100,0x85e2baf4e2b0]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 44 199 [0xa23034c25b39e79cf3,0x5d203582bf2035801a,0x5a035867981ae0ae7,0x9c06c0036001b200d8,0x61ce03682bfa901ae2,0x3602bf2701b]) (by decide+kernel)
def stopd5_8:=stops 40 [0x7e3f020d78e6bc28ae,0x969d579d15d6af15c8,0x12d2ba90969549020,0xe04184b4e612d14571,0x825a755a12d2b901c7,0x1818d0f812d74575c0,0x2170c009418001227c,0x6004a0406303002c0,0x25090218180148286,0xe7c0c0032e76523030,0x343a8118687918683a,0x800750804b8024410c,0xe580406002329116a8,0x4208180091080c6004,0x80029279083000524,0x47a6001d4501180091,0x60008d9d42000cb9d4,0xa8011695d4832401d4,0x2e40570cc879803]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 32 217 [0xdc1afd7d6606d8cabf,0xc01bc12b037401b800,0x58c0df075c606f0037,0x81acab03802692eba,0x120710038005607]) (by decide+kernel)
def stopd5_9:=stops 40 [0xd5983cc01d45ae00ae,0x67004412b83248fc01,0x64ec44300570648014,0xec0028464ce01384,0x2b81180139240d930,0x556570200482732228,0x5730b8fc88e00ae00,0x22595c89200ae2ad0,0x12f19b2b858c00a398,0xb825e00ea12f0140ec,0x131405708042620122,0xab1018024489a00ae,0x208008505588040112,0x800338b644003a82ac,0x10600830044f2b82ac,0x5807467055a02782ac,0xee3365704783366705,0x7c0419b2b830cd95c4,0x4f200045183c00]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 25 227 [0xf5f158573581c01d96,0x8d6eeee55ebf5f9eb,0xd75ddae637777]) (by decide+kernel)
def stopd5_10:=stops 40 [0x811e0042823c80010c,0xb9e00a076527800ea4,0x41883c0067004512,0xa7800ce78809e0419e,0x8f0021411e00a0865,0x4c001e4c1e0074675c,0x9a1e3c82300079280,0x841000792208d0f1d4,0xa020079221000f0a48,0x90c4003a88f401e3a8,0x7846cea1000f504a0,0x141003992003d41280,0xae4550057229802b89,0x15c23a1801cc0115c,0x78ecb800f504a1164,0x107696c0116cae0d70,0xe61d90057040ed2b8,0xc3b4ba003825702fc0,0x1300ed3c85e]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 20 230 [0xd964aeb85635baec79,0x1995615a7ec92b0d6]) (by decide+kernel)
def stopd5_11:=stops 40 [0x75f870caa08c03b4ea,0x750260386790e19b79,0x500980088980460386,0x5301d9007504600222,0x40987e00910bdfe007,0x22600051d48bac001d,0xa08c001c4882026001,0xc0020228ea6000704e,0x20415a02224844e00a,0x1d410dc4ae1db0c00e,0x1d81117c01d41076c0,0xb07fc1003983e45f40,0xb08046003b05fc04e3,0x92004612b83640703,0x9831b980398364300e,0x65704ab42b801019c3,0x23295c12b90ae008c,0x60a5a02b8b6c01c398,0x3b14000913b0628687,0x31464]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 29 234 [0xe8d79e42bcf3cb8baf,0x82b764892b0ad2effb,0x20853f75d4fd]) (by decide+kernel)
def stopd5_12:=stops 40 [0x6288880ec500091cec,0x3b0128687328683ae7,0x40761baa02b9464467,0x1457280013273234a8,0x594ce0c2ca70e6165,0x11652b830c594aeac1,0xac2c4ae082ca70ce08,0xae10182c4e646d1f91,0x88a2ba905895c502c4,0x8616257060b1387305,0xb300147504085895c1,0x89e401c39800458a3a,0x40800bd398005e8a39,0x4ccec46f00266760,0x273238802b8aa47e0c,0xc00ec4730057060012,0x72481061b200ec2270,0xae0970138e40830402,0x12e0051cc011d4]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 24 221 [0x6f82208725af77ddf2,0x8f6a46f81d8180ed00,0xee1eb252076]) (by decide+kernel)
def stopd5_13:=stops 40 [0xc0092ce60400924e6,0x5c33a80ae1030c00e2,0x3882081803a91dc01,0x410309700910819268,0x41f50110ec088f2570,0x60bb685b05d8601112,0xe2817600e6103ea00e,0xe42b8b74015c1b6d0a,0x8600730a880907606d,0x534057082e1007316f,0x20801cc2a215a00ec1,0x23d95c1ae0221d82a,0xe3447d2f02001dd338,0xce24f04d0d647f685,0x4ce04d0774d624f08d,0x4196c90208b608d077,0x4d111e4481343c812,0x2b820268730220d0e6,0x1206155389a50]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 48 238 [0x92d7b5efa573ae9bee,0x92d7b5efa573aea5b2,0x1a7e4e08d615d74856,0x563baf39e35e431e43]) (by decide+kernel)
def stopd5_14:=stops 40 [0xcd48554aa4810554ea,0xcd0830aa9cc1880aa9,0x830aa8a39830aa86f9,0x107280492e041553a,0x2152848180042a401,0xa92520010a7424080,0x908300085490310001,0x214524818004286fa4,0x2915c0800215280c00,0x248208004884060030,0x49a830048920800292,0x14b5003aa908040122,0x41260130101824c024,0x803882080930094080,0x244104065804884128,0x20e7d400ea0e710080,0x100054c48841001312,0x30db80483506013122,0x1802441802429c420,0x49113d880c01222e31,0x610180324904001671,0x4100029060c0050ce]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 59 244 [0x63ccb5f1e7af22e5e3,0x576b3c95665c8b3557,0xafb1ac6baf55577bae,0xd555c90aceb2ac6baa,0x57eff922d7ad755efd,0]) (by decide+kernel)
def stopd5_15:=stops 40 [0x4068900092082080e6,0x722001221040032490,0xa19cc208000874884,0x10610184840248400,0xa418ddc30039a16a0c,0x10827d002922d41800,0x5a8300488413f80149,0x84480f22816608e62,0x889000fb3c8a024073,0x808d04012210488004,0xa08024448a0200910,0x22488410008922102,0xc9242b50400e62808,0x1b3981001433984020,0xaf3ab905a803a81001,0x75120b5007505a800,0x57080d700736a08d0,0x8048ae082001224870,0x610400057a44104102,0xb04d4714ae200046ce,0x5c135007509a801c73]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 39 251 [0xceb0ac6b8eb857eff9,0x32af35efd75c394d6b,0xbf42b20dbd7e957ee6,0xa0addf21cb196ebfc6,35]) (by decide+kernel)
def stopd5_16:=stops 40 [0x75041c52b8a04714ae,0xe08f0038e765208f00,0x24410de4ae0801224c,0xa0033e28e60a701285,0x915800c8ec0c0055ce,0x5411b6001d44835800,0x5795c900323b290919,0x76524057158802b801,0x761009300765200916,0x10609300920498014,0x76049807476049a02f,0x750658014730a68014,0xea0e74057073e44c,0x2401cd9055cba0e724,0x601312200ca61d8087,0x61231457101232b890,0x9d56848cae041848ce,0x8d39848dd15d702091,0x8642b83644]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 28 260 [0xcad0b65b5b75759763,0xd7253f644de531baeb,0x190e65f5e90af]) (by decide+kernel)
def stopd5_17:=stops 40 [0xc857020d90e6c828ae,0x647664745764a0575a,0x18a3a894c00a3a8026,0x49100730048f2b8014,0x3427617280146706,0x138ec0d90028ce0d9,0xe28ec1b70028ec285,0x29060a700c8ec005,0xce6712a80146705382,0x146717480146700145,0x73000b9647612b80,0x338906001729124986,0x829011c29015c00520,0xec840191d81a20051d,0x1d41801c64920014c8,0x3cec002821ceae4005,0xc901d80077cae20004,0x747200c8ec6480ac00,0x390064]
set_option maxHeartbeats 0 in
theorem stopl5_17:stopL5 stopd5_17:=stopg5 (stoph 22 262 [0xf4fcbb65dbf7dcebf3,0xedb176d93efe96f7fc,0x26eb622]) (by decide+kernel)
def stopd5_18:=stops 40 [0x10ec8e80010ec8ec,0x3720010e750054c8ec,0x209080147610207007,0x878a3b0309080389,0x43d24840830010f510,0x245081001483020c00,0x8306005d6734224180,0x800ac8a33a106005d6,0x241800a48800ef8a33,0xc3628ec00c3228ec,0xc3e28ea00c3a28ea,0xd4c4228ae3630028ce,0xd892e0051d492a0051,0x763118a2b8bbc01769,0x570049914761598014,0xa4475120028ea0b314,0xc32039800e58a33800,0x129cc482cc3004882c,0xe624180204882cc13,0x224889064071120c8,0x2418]
set_option maxHeartbeats 0 in
theorem stopl5_18:stopL5 stopd5_18:=stopg5 (stoph 21 252 [0xbd4ab6d6b64490af29,0x9afa9481fc3d77beb]) (by decide+kernel)
def stopd5_19:=stops 40 [0x6fa91120c00ded22,0x12444830037f488906,0x3a82342ccae49b0401,0x60424166751208d0b3,0x92d82cd89cae0b3645,0x15c18616608e60b309,0x203a89046a03a82350,0x151203a8415015c109,0x98265016c111203a84,0x57314a02f030c1203,0xe0d015c70280ae49d4,0x2340223a89082803a8,0xea240191d0480323b0,0xcab12200122240127c,0x186481004889000993,0x4a13a823401be9d4,0x9460111d4011323b09,0x20013288f2008991d0,0x4044125b0618200892,0x2b0200c92]
set_option maxHeartbeats 0 in
theorem stopl5_19:stopL5 stopd5_19:=stopg5 (stoph 27 255 [0x4d5242bc853afd7fae,0x4821001071ed25ab69,0x4247a904082410209]) (by decide+kernel)
def stopd5_20:=stops 40 [0x2000264e6040072ce6,0x5200264e60445200e6,0x402529d95835c01cc4,0xeb494e575a2092b8bc,0x1d9692a401d810824a,0xba398025595c102019,0xad2b82003853b000e5,0x896200ea0095e57004,0x1059d419a1ae00e60,0x4e4025026e0191d810,0x415e765c00c8ecb810,0x39c876720015e75006,0x39007604169c876041,0xb7647609c807476101,0x324076040d14076000,0x1021d01d4139203a82,0x4e41a201280829019c,0x80324a020688014860,0x6486040010ec92809c,0x4e40052141000a]
set_option maxHeartbeats 0 in
theorem stopl5_20:stopL5 stopd5_20:=stopg5 (stoph 21 263 [0x9be0850cfa08480e7d,0x5bbbba7e494a7ecc6f,0x1925]) (by decide+kernel)
def stopd5_21:=stops 40 [0x3067304002821d0a,0x209745717880747604,0x10308acf800966e8ec,0x19e0244f818457a0f8,0xc080c33c261e0244b8,0xcbc289f05e1068cf07,0xf079080de272603083,0x11079e423c0a3c8410,0x1e1c1e40bc07d9e420,0x7e05e271e81b3e0bc1,0xd3e18bc7e62d1f98ac,0x64a0c048b63e0c0c1c,0x460a1818d92810b863,0x2e18db425042260636,0xc6313b0614c0c6c98,0xcbc946616b22b3e17,0x8b597233a0b59f1997,0xa2d65c94182d674848,0x88e69f0b860489d241,0xc04]
set_option maxHeartbeats 0 in
theorem stopl5_21:stopL5 stopd5_21:=stopg5 (stoph 29 267 [0x69fb2e6edbb215bb29,0xb6d1b6adb66c2b6eda,0x6e3add20af255b26d9,0x325585]) (by decide+kernel)
def stopd5_22:=stops 40 [0x54ae0912e4244e1cb9,0x31210c60244f15c122,0x12110b865e4a04065c,0x250c0c6894085c1ea3,0x81ea32f1d8b883461d,0x3b1731995a1e632f1d,0x49e408c0c79e4b860e,0xc71880cba72420ba0a,0x1799662170a38c4105,0x89708d9562173838c4,0x884079de3a8407ade3,0x85c1eb3921100975e4,0x85c45a71885c56e718,0xc4025c39225cc6a558,0xc12e0fb38c42e2f338,0x79082ab2cc40a11934,0xc6501181c91081491c,0xc40a49079e45010a49,0x56501186891082ad2c,0xa0cb9]
set_option maxHeartbeats 0 in
theorem stopl5_22:stopL5 stopd5_22:=stopg5 (stoph 58 268 [0x21e3c088072e6dbb79,0x794d3f02241c088870,0x443a08806ed8220173,0x450022401130089804,0xb6d9bcf32044c2bf20,0x79822a0ae75d8b46da,0x58022e011605a044c6,0x5c022c28115008b004,0xadb8ac6c0e01104]) (by decide+kernel)
def stopd5_23:=stops 40 [0xa9868751430d075d28,0xca1b2b8ad28c6e5585,0x3ab8ae5d18ae04ba71,0x83d6f4e3b1706295c1,0x78e6bc45a5715bde2b,0x95c3321e778ea041eb,0xa3bc762e43f2baf25a,0xcb98e4ae2d7bc572e1,0x123eae63d2b9731d95,0x3218fcc823f31f8fc8,0x81a6204c5c1c6c8a3f,0xd30ab1008722415620,0xe93c157189e0ab10e0,0x639f04ee34a5705584,0xd104f20063a28c1e0,0xe450230786c8260f,0xcc8e3f6e7900d504f2,0xf2313]
set_option maxHeartbeats 0 in
theorem stopl5_23:stopL5 stopd5_23:=stopg5 (stoph 26 218 [0x458696f4b608a8a757,0x400718cc2b045c2bf0,0xb81180e0460023000e,0x9007302b80e5008c82,0x4c11]) (by decide+kernel)
def stopd5_24:=stops 40 [0xe4c1e06293c13af09e,0x71e878704b904c0f0,0xc79e423a0ba1e423b0,0xe878f2e87a81f008f0,0x3a1f6598811d1c796e,0x47872445047411c62,0x87a81d2501343c9114,0x85ab43c7514dc78e32,0xf12878ae4e94112855,0x69d808bd4b6101ae78,0x2bbf0768eb9d9f8607,0x8e605f83b4e61d90ed,0xc27902605ea7902fc3,0x50c0e1d03cf80430e3,0x13088393061f86076a,0xfc1da3ae947e1c12ac,0x43b4eafc1da3867530,0xd4885eff0769d4c076,0x18261f872440987e0e,0x3c25ea5d02fc3c27]
set_option maxHeartbeats 0 in
theorem stopl5_24:stopL5 stopd5_24:=stopg5 (stoph 35 281 [0x98e35b36f215e59379,0xac6baed5bc85615957,0xbe7afc956d9b4ac2b2,0xf38fd7bb5f1d7e55fb,0x376]) (by decide+kernel)
def stopd5_25:=stops 40 [0x889c116a08784bd4f2,0x3258fc504ecae6491f,0x68fdf078cae283c657,0x71404d8e60439a5b32,0x5d8f25193cae288da5,0x2573288fc12e576589,0x84da1d896ed0ae2855,0xd90972d4a32995c30,0x1765aa058fa20628b3,0x75a15c502eda1cc2a2,0x120431e7932a822d8b,0xf204cae5b024431e79,0x592d897470791221d0,0x6bf42d8174647a026,0x15b3cb732e96ccb63f,0x2a421883e085487774,0xcf821437d218419f04,0]
set_option maxHeartbeats 0 in
theorem stopl5_25:stopL5 stopd5_25:=stopg5 (stoph 30 236 [0xe048c7827ae0488673,0x5e3af5c2104507827a,0x824a08812411823633,0x9302a8]) (by decide+kernel)
def stopd5_26:=stops 40 [0xc10a70867c10a2921,0xc10b18f43510c5ad2,0x880cfa324418d4cb5,0x219f0a19c62033e649,0x6a0cf9031019f090a4,0x19f0a40cddc33e38e1,0x17b8e3c88543ecb3d4,0xe31056259882af2cc4,0x933c69087071d2d418,0x8e4c040498a3c44100,0x1c62024dc1e2201049,0xc97102a31ac1ce21c,0x10f18f210ca31e8285,0x870c8e51010ec8f110,0x31056628f1e4286598,0x61013a88f2d411a18e,0x1cc0997cb61013ae0e,0x244483ec71e4502741,0xe4501221c911228087,0x2041471]
set_option maxHeartbeats 0 in
theorem stopl5_26:stopL5 stopd5_26:=stopg5 (stoph 20 244 [0x986412505c12419cf3,0x7faf5e881240092804,0x335c6bcd7f]) (by decide+kernel)
def stopd5_27:=stops 40 [0x3140490673086438f4,0x9140434e7314661047,0x6648be4b3241f631e7,0x42071921432cc915a9,0x8a3838c4046b838c91,0x285f271922809a2444,0x4228c7908105707192,0x1404d11244211323c4,0x472940518e604cc65b,0x82398417da03c8a026,0xa0c49e50134418a240,0x604426d0e62809a0ee,0x60b504d0e604d0bf4e,0x728092e4e604d0964e,0x9cc5013339cc51994a,0x5ca729b9a1cc5011c4,0x6e0c5398a0f295c503,0xb41d73b0a6e15b38ca,0x7f687614688fa76109,0x144]
set_option maxHeartbeats 0 in
theorem stopl5_27:stopL5 stopd5_27:=stopg5 (stoph 16 251 [0xfc5575558202010019,0xe18c0ff135c6081003,0x11d15ff1f]) (by decide+kernel)
def stopd5_28:=stops 40 [0x9e16ad0ce2828ed0e6,0x5a0ee99c50435a1cc4,0xa685725725db42b82d,0x16ad02bceae416ad0e,0xa790a11b25ca33495c,0x2b471ca2cbc102b618,0x92f0a0479cae1e71c7,0x39222150c38e61c70e,0x38c5e0238b2d89067c,0x121c92cc27424cbc09,0xbf0aef8c8ad09f645e,0x78cd63f14286c93a13,0xd2d810d48a3586a591,0x71a4f021a944790266,0x12b89093a28e349e84,0xc6e423918d610f8c5e,0x793a21e3be4ec210f8,0x3398f6ce23e8efb3]
set_option maxHeartbeats 0 in
theorem stopl5_28:stopL5 stopd5_28:=stopg5 (stoph 14 243 [0x504100206011f198ff,0xf3d3f0418020c01050,0x47f7f8]) (by decide+kernel)
def stopd5_29:=stops 30 [0xc6fe719208d0c3922,0x4264b604cea88f208d,0x510e3c8904c8e3c827,0x4872cb31a70992d826,0xcc30c93838c91c7966,0xc5b0225b4479122292,0xca0696a132c8b50998,0xb490597227a4165d04,0x27ac8bcf82d215e748,0xd83345463584e63178,0x91ca1a23065a8c1c62,0x1832cc60d916a19ae1,0x4686295c30610e59f2,0x86295c2da11a18a750,0x1c0]
set_option maxHeartbeats 0 in
theorem stopl5_29:stopL5 stopd5_29:=stopg5 (stoph 5 263 [0x4aebc75e3]) (by decide+kernel)
def stop_d_5:=((((stopd5_0 ++ (stopd5_1 ++ stopd5_2)) ++ ((stopd5_3 ++ stopd5_4) ++ (stopd5_5 ++ stopd5_6))) ++ (((stopd5_7 ++ stopd5_8) ++ (stopd5_9 ++ stopd5_10)) ++ ((stopd5_11 ++ stopd5_12) ++ (stopd5_13 ++ stopd5_14)))) ++ (((stopd5_15 ++ (stopd5_16 ++ stopd5_17)) ++ ((stopd5_18 ++ stopd5_19) ++ (stopd5_20 ++ stopd5_21))) ++ (((stopd5_22 ++ stopd5_23) ++ (stopd5_24 ++ stopd5_25)) ++ ((stopd5_26 ++ stopd5_27) ++ (stopd5_28 ++ stopd5_29)))))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl5_0 (LevelN_append stopl5_1 stopl5_2)) (LevelN_append (LevelN_append stopl5_3 stopl5_4) (LevelN_append stopl5_5 stopl5_6))) (LevelN_append (LevelN_append (LevelN_append stopl5_7 stopl5_8) (LevelN_append stopl5_9 stopl5_10)) (LevelN_append (LevelN_append stopl5_11 stopl5_12) (LevelN_append stopl5_13 stopl5_14)))) (LevelN_append (LevelN_append (LevelN_append stopl5_15 (LevelN_append stopl5_16 stopl5_17)) (LevelN_append (LevelN_append stopl5_18 stopl5_19) (LevelN_append stopl5_20 stopl5_21))) (LevelN_append (LevelN_append (LevelN_append stopl5_22 stopl5_23) (LevelN_append stopl5_24 stopl5_25)) (LevelN_append (LevelN_append stopl5_26 stopl5_27) (LevelN_append stopl5_28 stopl5_29)))))
def stop_x_5:=toC16 stop_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_5:1190=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 188 188 1190 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=1190) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x35671260035628ee,0x6acee0c3003567706,0xfb163b99dcb17c1020,0x847cb17dda0163f038,0xf809d8b1dc1bb163b,0x7e760ad007630ec0,0x2580bb40009a08fc0,0x9608fa8007604ed00,0x5e76500162580bb280,0xec0bbec00fc35500,0x212c11f0120fc0dbec,0xee09d80484b037601,0x744e623e00fa0897a0,0x7708fa0d803b89cc01,0x770411f00770611f00,0x83760ad009606006ae,0x77001f12b83001f13b,0x8024dd800a3b887600,0xcf25f76405f020dd,0x83200be]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 197 188 [0xf937baeb548df22622,0xe6637e4ab91bcaee4d,0xf6cbb211d9ab8eb76a,0xad6b733b25922b66ba,0xc6131d641592565371,0xe4a9c35b9c12b2521a,0xebb65b3afd797f84d7,0x564c5596488bfc26b,0x7529224af23595695b,0xc9bc8ab271d59a7add,0x4394d6659591515652,0x4387c968eb2aca4eca,0xac6105652c93b2eca,0xaaca38d3610b2b58c2,0x8de62b6ca5ddddd9aa,0xcae2ac2455b26ae2b3,0x30726d9079525]) (by decide+kernel)
def stopd6_1:=stops 40 [0x813b00a0965aec00ee,0xae08012fceeec0281d,0x600baec01d1dc012fc,0xaf401dc18af401cc54,0x210019c7221801dc10,0x3117803b88bcb17c72,0x2117803382117803b8,0x2ff0cf2c7e058962f8,0x33cb1f81c619e58ee,0x33cb1dc1833cb1dc3,0x33d2c0c300067a581,0x3b03000cf9c9604180,0x3b88000cf3b80067ce,0xc083000cf49800678a,0x3bad000cf3b833d017,0x3a80067ba3b99ec200,0x3a8215f803a8315f80,0x2f82160803a8316080,0x387b06231007300359,0x4231007711880]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 195 192 [0x80dc0135eaff924876,0xa6ac406884fcb41594,0x5577a71ceba1d2c522,0xf4a1501bc332a40dd1,0x37c25c11206e82bbd,0x78539e92d7953406f0,0x13175fefa0700290cd,0xcc070009af2203801,0xbb17f901c20bfc0e1,0xc90070026038c01c4,0xd60459f3819418bdf4,0x4d7818835faf2a40,0x80388116bf5e11d039,0xebddddd21dddddc072,0xbaf4840e3006f8cf2,0xaf22777717976701ca,0xac773f40e61edc775f,0xf40e71e94abebc76be,0xe80c1afacd526591fb,0x5f40e809a8e81d200,0x40e919dce081d600ea,2]) (by decide+kernel)
def stopd6_2:=stops 40 [0x66019f4ee35b0c00ee,0x88cc01dca08cc01d84,0xaea58108cc01dc1,0x147728002ba712caca,0x2f830015d38930015d,0xcbe0c3002ba7720e80,0x3b820400ae9dc0107,0x3007c069962f19fc20,0x3007e060d30076080d,0x3007606980587e020d,0x58676060058676040d,0x58a77060058a730400,0x6007708b88007d0400,0x4006708b82006f08b8,0x2da04eec82165f08b8,0x10b3b842cb17c004,0x85ac37810010b3783,0x10b33820010b3b80,0x73d85f146851ec3e82,0x147b131f5b0e4cbe1]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 213 236 [0x4b98aac508ac14b939,0x1be6f9136423649829,0xe46b2ad2bcf7ae2b2b,0x8a6f98d6571bfef320,0xc9133257537cc2b739,0xe2ae318e2c9663c842,0x92b285592bb3559a48,0x7649d9af5a2acbec23,0xf842cd5386b23ad6ba,0x8b295d2d652aff2957,0xa957d38efbf73ecc74,0x75d2a4b254fb4a427b,0x14e73d3924adde6bd7,0xd51d631d1acab6aeb2,0xc6ecb1e63775592af3,0x8d655e435c29cfcf3c,0x59635acb1a5758d5fc,0x57779e49dabfc9d69]) (by decide+kernel)
def stopd6_3:=stops 40 [0x8147b0ee04147b0f6,0xbe28fd858fac858be,0xb1f41c7b0b1dc21bb,0x36c2c776c4c58fa11b,0x80c036244136163b8,0xad40361f420100d899,0x873c0263e820801b12,0x64ab26c4c7d0e7802e,0x4a8200d8992a0c0362,0xee200361dc14e1806c,0x17c08300d89300d828,0x4806c3eb6202f908c0,0xb844406c3e8034197c,0x1dcd0a1001dd6806c3,0x12a483ee00fa01b1d,0x77521250075240824a,0x77601f7007d044c100,0x77041f70077061f700,0x10125007706006ba]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 182 271 [0x1d970ff04486730e41,0xe6c11407db04480226,0xb60898cc3fe3045411,0x5fe4af822c011505ce,0xdfbf692d1b6eaeb57,0x5aa9b822a2b194372,0x334dfb046402300117,0x8c8eadded608b8faf,0xa11822e0aee56eccb6,0xc5507fd63cd53b8c11,0xb0ec811a1408e0a046,0xe8f3e72047047ec811,0x5a43bb77e996cb1a5c,0xf3cde08b8047413579,0x300116049bcf26d986,0xbbad208f0487d2ed82,0x6d2cec11e094823e16,0x23e1dfae4aeab2fe96,0x77efa55b2739dc7c78,0x735fa51b2e754475e7,0xcc23b46fc1201195,0x3fb37e09084e79c609,0x1afd78244121c]) (by decide+kernel)
def stopd6_4:=stops 40 [0xc24a01261250028ee,0x7c01a1cbe125405f02,0x4aad092803b9a2401,0xdc1003459dd7020928,0x33b9094017c24a01d1,0x64203000dd4882004c,0xd400374fa1008006ea,0x4c1ba950410003752a,0xe8a3b88000dd3b8200,0x17c083000dd498006,0xeba3bad000dd3b8375,0x3803b8316380398006,0xc962f8d7c3003b8216,0x1f90077241f9007d0f,0xe61365f041f9007706,0x1461367d04d9c997c2,0x84d9dc0828c26cf648,0xa1365f346962f82051,0xd963b838c26cb1dc21,0x7803e8204d963b8304,0x120e]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 98 289 [0xfde5bd9bf0f2a4b9d7,0xe61234a4b9d682bcfe,0xbf71e79ae576ae8e32,0xbc948cababa15fb8ca,0x63b58eb38e32ae38ce,0xac614e69ca72929ba5,0xcf3afd7963c8531c79,0x5c2bc978c6bccb271b,0x15976ecb2]) (by decide+kernel)
def stopd6_5:=stops 40 [0x13695240c0026d2a,0xd9d49290009b4a9204,0x51dc40004d9dd48004,0xbe0418004da4c0026c,0x9b3e826d017c84e00,0x136770068f2f8900,0x136953488400775a,0x9802f8004dba3bae04,0x28d00770228d007b34,0x80028d0e361005d04,0x5000ee17300a8de173,0xc5d50e1730800ce173,0x8de00a85d4de080028,0x4ee50005d4ee002ea5,0xcfa08005d4ce08005d,0xf28001467126c00028,0x33b860428cbe00d2a5,0x3c85f210802fa9000a,0x1467b04040028d260a,0x770400146712669700,0x34c8400]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 104 283 [0xc715d8260238f31e73,0x1ff1c60968aa04a850,0x2900940cfd7ebd21ca,0x6412098804bc025601,0xcc0264183c13109482,0x4d00c7070a4a32204,0x960dac89898de9fe9,0x86ce94e7ce94e7ce44,0xb3f3c9b3f3c136009a,0xd3b0e799be6fe694d4,0xf9c25ce1bac812d010,0x9d693adc]) (by decide+kernel)
def stopd6_6:=stops 40 [0x838c584b1dcd3658be,0x93041612c770bb962f,0x858430049858431000,0x524c2c218006fa4d0,0xfa1770c00e61610c0,0x3b87cc01743e62ee0,0x770417700770bb9b18,0x58bc0098a57040098a,0x151f8109d401d84ea,0xd401e846a00b1f846a,0x5401ec108d401d8088,0x151bc10e5401dc08e,0x10019c602a001dc602,0x45405f0528a297c602,0x450058de14500a8de1,0xc28aa001dc28a58be1,0x20a2803b8515a7401d,0xc0317a3f020a280338,0xc14a0bd1ec003c7d1e,0x29427a3b851fd16]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 177 311 [0x5cb9bc26f8e3379be3,0xadc96bc986e63cf5e4,0xca3b9201a1225b9091,0x95695918d245b1c75,0x731ae308e8f3435c61,0xd64458cabc9bc8a3cd,0x2e5c2164a454d48b18,0x8838729056520aea59,0x843efa1fd097f79b38,0x70afdf6ad52f72149e,0x886e7cf526262f9b30,0xf0e5f3cf290f0e539c,0x9fcfcf0f09317bee4b,0xcab2301a60342b2ac2,0xcb878bdb2cc158721a,0xd2b22c8c17963297e5,0x13ed0a]) (by decide+kernel)
def stopd6_7:=stops 40 [0x8f64058be10d01e8f6,0x8ee0e3f458ee10df45,0xd163b817a2c7b28f45,0x3d25812a03d1dc13,0xa4017c09400f4930c5,0xf600d3e5f058fa2f90,0xf60db01e8ee0bb01e8,0xf60b305e8f63650400,0x26448100f4990241e8,0x4c08800f49302008bd,0x7350840077040403d2,0x38830fd803a807aa07,0x3a820fd803a830fd80,0x3b82002c93a83002c9,0x70e8806a33b8d9c300,0x7061d10073061d1007,0x3001bf1477041d1007,0xdf8a49a1060037e9,0x188b1f8d4a1001dc18,0x600058fa0]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 152 328 [0x4f97e45ec5615e43fd,0x7d6cb10589b275bd61,0x83c885e4cc3585652f,0xcc790ff735c3d9883d,0xf723587fa41e95fa12,0xc6bc8d614acebf630f,0x267b4cf684b3e7faf3,0xb9a734e525f8eb165b,0x31daa563b94e53d3e3,0x21c3e4aa938efb4e53,0xa4109c7539494b9105,0xdab2aceb4adeb1855e,0x15e7ad76fb797a121a,0x37eafe44]) (by decide+kernel)
def stopd6_8:=stops 40 [0xf818258bc0c15458fc,0x2c7d605458fa5588b1,0x5458ee0a12c5d2a0a1,0xd2a0b12f832a2c7728,0xd00548567735380547,0x72e1ee77600072e7,0xc1007c600c100a938,0x3c4fc0c10042e7e60,0xd818201507ba581820,0x830402a4b0304007b9,0x830401f81830401d81,0x151679dc1820161f80,0x1ef88eec00311f40,0x5622cf4b140055892c,0xc47e6000ab127001,0x311cc9f9800623e30,0x14388f800a82871270,0x88e6cfc2370188fc00,0x7c47600541ef892c01,0xac496052aac47e000f,0x1802]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 186 348 [0x17f97f9642117fbb92,0xd0ff0add7632ae3c91,0x655b15d0ff0ff8f211,0x237c71b39dc9164b85,0xf341a435d646b772c5,0x74565773415bd6eba6,0xb34b255e9d5dd2c5b5,0xb6ba9646ba93aead66,0xab08591adc559b9bb9,0x591574e9ac9d9ae72b,0x61b98cdee9bd88b241,0x975dae44e856c45563,0x71b933da67b4db6957,0x6d64dd6e68dc69a0d3,0xee4cb75756bc986cde,0xc8b2ee4a36d5dd30da,0xeba44ee517d5896b9a,0xd4afd3ad6b9ac95ff2,0x67]) (by decide+kernel)
def stopd6_9:=stops 40 [0x3f1200c47e080188fc,0x188fc0c0311d803126,0x2173e8062387e560,0x2a0f74ab0000f13eb0,0x8151f580007b9d5800,0x5495605001525414b,0x1d58000c09f41b00,0x907d601800fac0a,0xfa058001f41b0003ab,0x80547e2ac85f6000b0,0xe1427d216805477354,0xa54003c4284fa0042,0x7b8509d401507b85,0x509d41802a0a14a8,0x28561f40800509f418,0x40151689f8a9017c00,0xc0151659dc6c20151f,0x2170f73b88dc010b9e,0x2a3b88dc300549300,0x2a1d32f90bc]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 207 383 [0x5d4aadd59365ab9576,0x92af2cd926cfb9afa5,0x86d3b71e6337e7de5d,0xd76329bf26fc9beb19,0x34dba8f36e37b8dfe5,0x8646ef2ec9d799bf3a,0x8c6baa62dc6ecbb973,0x3cd78e318eac798c2b,0xecc615c655fb8fab8f,0x85b71bdd76451a26dc,0x5d37e6b35eb3996376,0x6f3ac791aeaec695b7,0x91e46bf655fb4add3e,0xd71c79fbcd7194fdb2,0x34dfaf5b6cd057455c,0xe3f5d99accb6445eab,0x4bcd665bf5e36446f8,0xdbdb8cde35904be4ba,0x79ab6dc5f29f79ab6d,0xa6e49f]) (by decide+kernel)
def stopd6_10:=stops 40 [0x43100a8fa6ab00a8fc,0x3c4e6cf636b00a8ee,0x7b8789dc0151b49dc0,0x789cc1802a0f149800,0x199dc003c4e1ec1800,0xfe97c0151669dc0152,0xa0a50ca8ee1fd1f950,0x5f0568054773000a8f,0x151dc01abcbe6ad00,0x547d0c5001525835a,0x39d2f836c02a3bb30,0xa8fc54d0be0069e5f0,0xa3b840600a9260e500,0x54770600aa524c5002,0xc01521c0154e3ba900,0xa851dc1802a1487420,0x83005493005428ce00,0x900547d0600a8e24c0,0x8980547e006b12f8]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 246 379 [0x9e5c5e38f2e2fef322,0x1a600d202206987bf7,0x9520cd837fa51b0e1c,0x1a700ce0062c7a4db0,0x35201a8054948b9d48,0xe926c89d06303148b8,0xe19237a4b833a018d1,0x83561d741aa06f8c18,0xae9739103582a46f37,0x8de0d6876d40d6037b,0x3b622e440d70a73133,0x92044c45fdfbcd88bd,0x64c311be38da9d741,0x2f55afd797af7d275d,0xce2f183001ce06bc17,0xd78f7ef30604517a76,0xf7edd8304281b00440,0x83140d88acfd73bd97,0x4d3988981b211c6ec1,0xc2020d94aa9381a9,0xe75b06a06783400195,0xb60da02206cc248b2f,0xcf0063c649367ab4e,0x6201b009069c034a12,0x9210684032c3d20d83,0xbf79830a1c5206d414,0xb93036a0df1c7eb8bf,0xbfbcd9c5c]) (by decide+kernel)
def stopd6_11:=stops 40 [0xdcd6600be0c300a8ee,0xec08100a8eeb40151,0xec1d50070fc0c3aa0,0x4fc0c00644ec083aa0,0xea0800644ec040064,0xea0432600fa0c3260,0x4fa0c00654ea083260,0xee0800654ea040065,0xcee0a50028ee0a5200,0x8024c00a9cae0c00a9,0x3052860071260a5041,0xfa0a5405f0a386007,0x8021c010dcbe0a5240,0x7c14a10200ee0a5080,0xc43851c01c3d90e401,0xcc1051c01dc14a1001,0x820a38039851dad401,0x829403a3b82004c739,0x9a10021c14a1080043,0x50e0a50801d21c14a1,0xa5080045]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 259 390 [0xe3d2ede7e787fbcf2e,0xcbfbf79e5c10688032,0xdb0f6e3a75341a905,0x7201b700dc0606dc7a,0x1d6606e467f7d98e83,0xd04e06f0037601ba0f,0x3840de0206e85381b,0x6fc3c74881be00dd,0x42b41c205ec1c100e0,0xdf838e8382081bf14,0xe2807104c74881c30,0x38801c704ee3cc1c60,0x39001c40f1d071810,0x400df806e87bafd791,0xb00db009074839201c,0xb9e0e500714038001b,0xe5838ecbfcbfb423fd,0x1c100e6006f07b9e0,0x39c01cd00e580838c,0x94d63cfcf3373706dc,0xe8420e5048c8c67a44,0x782e9071c038401bd1,0xadcd20e6077a92e0e,0xb87973a4a5d83a01d9,0x83c60e80073c039a0,0x1074467e799b9b8370,0xa2081ce19f9e45f97e,0x683a401b9040e90083,0x83a4129ce94c06c8ff,0x72826b18cf48929091,0x433a5230a03658c210,0x7c3d0e94843039103a,0x1cf041d20e40070c03,0xcf683a823074c6bc8,0xff683aa]) (by decide+kernel)
def stopd6_12:=stops 40 [0x7600b1f41c65fe00ee,0x5000b258d6e00b1dc8,0xc01dc1c651e00ee2ff,0x8ee4c90c00b24c10a3,0xf41c621a00ee6b9005,0x4cd7600b1dc47600b1,0xec47600ba10d0c00b2,0xdc21a1801cc2043401,0xdc0105cb1dc1043401,0xbc18224b1dc01af4b1,0x7c10224b19c11270b1,0xb1dcc00163e8c0cb1,0x82962f8035f97c15a0,0x4a802c770d6802c771,0xcc00b1f4314002c960,0xb1f8d0b17c54a00be,0x2c77080c00b24c1ca0,0x4a2c93183962f8a00,0x100058ee0138b1dc18,0x1083002c87]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 149 225 [0x481481d60c5741d619,0x29020b705b4a55f04,0x5c1d800eb82a63075c,0x28e076006cb60ec82e,0x770241db15cc1da09,0x904b8022601dd01ebd,0x5120ed04e633d2e5d2,0x4adb148a9a076c27c2,0x77c03bc081ac09287,0xf004e6d4c52ce0ef8,0xe1c1e1049731339236,0x22801e20520fefa160,0x3b80210e1c1e30edd8,0x3c60387cf3a0fe8438,0x383ba020f202204540,0x79803ca139e7ec921c,0xb079c172f92f5ce660,0x169b3795369]) (by decide+kernel)
def stopd6_13:=stops 40 [0xc005163b830014590e,0x981060059260028b19,0x77120058fa0c00e164,0x63b80502c77040802c,0xcf9dc00e7ce1ec01d1,0x449dcd821801dc1001,0x44a4c0022451dc4000,0xf06001127126041800,0x50e2400224fa089405,0xb04001128704040022,0x11277061800893ba,0x892f820008958875a,0x4e21c10200224ee1d3,0x50e00112e8ee080022,0x684001128704200022,0x115438200089748706,0x3b8300179398200089,0x2277265802b8200179,0x7708380147704005,0xbc5e040099e7726684,0x8bc5d0c]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 148 457 [0x778696cb3efe9434a9,0xa52c6e96c1e900f400,0x9ccd429a40f502f7f4,0x1e41effefe4d34b36,0xe01cd00f58073803ca,0xd4a5a1e0f5807b003b,0xf9e14943a12d629252,0x4b1a52aebea4c9ff9,0x120ef82903da0a40ef,0x41c1ef00f6848783dc,0x4b394b5f183de01ee0,0x3e0093fc881f005fd,0x3e235e40f7024907a9,0xe938e83e00893fd318,0x433cac71c907c824a6,0x8afc895fabf293303e,0x903ea081f4140f9820,0x3ec2aae07cc1c73ae,0xa07e017307dc55]) (by decide+kernel)
def stopd6_14:=stops 40 [0xbcb0be0578be0d78ae,0x9695c904b4ba0978ae,0xe12d585f0212d2f830,0x9c0830300270104b4a,0x12c5c3001d890c0c00,0xba08606004b0318180,0x2327d085c00ea30d0,0x600264203180091080,0x1e93e8a1800750804,0x9200fa0820c004a8c0,0xc003a920430012a481,0x20dd803b83d4015d48,0x3b812e0077079802b8,0x1dd9832401f4b802c,0x3b83064803b83243cc,0x327716a802b8206480,0x71d818c009c9606002,0x904ae0c00904ee3002,0]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 298 505 [0x49594ddce6ac8aba42,0xb23adeba7792cf35eb,0xacaab3859aa76afc86,0xb1f9cf318e91652ba7,0x9673cd72d66f1dad64,0xf5d64616486b23ae9d,0x735dab966e322cad74,0xda4ac8ac44cc455dd7,0x36d97be9d6d471b2f7,0x3c84745671d97646ba,0x2533aa8aeaeeaec7e7,0xe4a390b75773ae9acf,0xaf543584cd35575e79,0xd577255b569cbd68db,0xd2b79a6cc2b2d75631,0xc45b3ede6b2b5e59bf,0x5611c41bad1e6c63b4,0x392a421bb9d5f4a150,0x3bc94929acd49296cd,0x1af2d5ea9db1153d5d,0x7ce709b3ca439f7d22,0xde5214e499929a24de,0x5d2a49b74e64de7926,0x9b947326ea59629331,0x598c772d5b42764aba,0xcf3]) (by decide+kernel)
def stopd6_15:=stops 40 [0x498c001477103000ee,0x524be3080be0418c00,0x568c003b9344017c00,0x40f300775c0860025,0xee0032e57040032e77,0x570013f14771800e8,0x600ee0c2c600e64d30,0x4c401d425e00ae082c,0x20161dc084c401dc20,0x61801dc1562001f426,0x610019c1560801bc15,0xf3c19b2f8b64015c15,0x7800fa790001f83363,0x33c00773c12f007724,0xee780161bc09e00378,0x1e3e023c0067047800,0x3c96028000f268c00,0xc00f244d0f1741200,8]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 237 507 [0x180484321dddc20319,0xa01020c846202270c1,0xa02051908ac0450021,0x1190c91045e139845,0x21b011982c615a4223,0x2422401038cb04480,0x8808e95352aa66082,0x2091908d026821e041,0xd52715211a8aa4a398,0x8a9608d8252e725211,0xd0472023815208dc14,0x8ec13823a0b1c4494,0xa29c11e0208e8538a9,0x7a0240011f808f8047,0xa4243012104f7f84,0x1104863bfc23e14122,0x2001841228effa08fc,0x230208dc471b325341,0x412482092014824701,0x8e3093004961824a04,0x93c046e08824e01268,0x29094026a8248045a0,0x541258094c04a407fc,0x80924104a8025203ff,0x30918115049a0b4127,0xa093404aa08824c012,0x55d784ae07fe825605,0x9646612c039984940b,0x964049802580125860,0x3b184b61c12d078e60,0x4b82a823823d05f42,0x974]) (by decide+kernel)
def stopd6_16:=stops 40 [0x45001e3a8402007932,0x41000f25400f0f49f,0xea400f1d4902003c95,0x1dc48a00ae2450c00e,0x3c93003c28ee2000f,0x8f202f8474017c0830,0x3bad003c77003092f,0xf0077121802b890c20,0xa81d81001ea0960412,0xf3a3bae0400792a007,0x1819dc0801819ec00,0x5f7e00570768fc10,0x2300077026000f617b,0xd300ed2e98000ed3e8,0x75300110f8603865,0x36f3e980bd803e987e,0x4c001e4198003a9800,0x2300075300070f20]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 329 570 [0xbc025c1e84b4023e19,0xc0025f14e09782c704,0xb802610c12d808fc04,0x576826301268098804,0x19194a3c23824e011d,0x28009943826405a28e,0xbb8fff7fa43a426601,0xaf3c2500133809703b,0x30909a024264012e84,0x4d2026809704a4024,0x9cb04a60244194a4bb,0xd04c0061304a833856,0xcebaa4ac824904cc94,0x619aa9a826a012a84a,0x11049e093f4feae84d,0x9581d741318a0984,0x12b8091432426c0135,0x86eafd5fb866bd83c2,0x26e19cff973a9babf2,0xb9d5565ec71d5763c,0xb04de1b309c04784de,0x104dc02700109604ff,0x739a82710137860964,0xbf38e75d57ee76eabf,0x83309cc17309c80472,0x50597ebd238aec784e,0x309dc67984ec0aec27,0xc838e6ab8aec784f03,0x3b7463b67304f41c13,0x13d84a4b2f618e09d4,0xcc27d0ec27c151f1e,0xd5984f81827b14c139,0x33676613b009f82534,0x3f82a42382355defa1,0x84ee02731eaf4dcd21,0x9e417d09607a1e1e94,0x690a00675484fa1290,0x20239df38e77dc92e,0x4278013a065e5aef85,0x13d809e81582590d57,0x198281014004a42820]) (by decide+kernel)
def stopd6_17:=stops 40 [0x800404ea0c00404ea,0xcc15a0221d8008e4ae,0x7c15a00e1cc082b401,0xd8a5f26a802b803619,0x1001499dc74200ae00,0x200088960280022268,0x202800126800051dc1,0xd70800ee090001c498,0xef0c01260801364ee4,0x3983bc3001493420,0x46e23f185802b86243,0x2b820c4803b876c017,0x3b0207780a09626d80,0x3b82185803b83bc050,0xa7b0030d2b820030d,0x7b040060a7702006,0x7304219007702219,0x1b1cbe17d00570d682,0x6c92f9374015c0]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 169 643 [0x6bafaa4e3ae4e5331d,0x9658a55f4a269aadaa,0x4affccf5bf6bb25562,0x2b861bee4a4a6fb9c5,0xae722cf9eaeece3737,0xaead75aff96575628e,0x677ddf4ad24b5a4ab6,0x39e917aef8583efa55,0xf269e948213dad67da,0x9566b98d7411c59182,0x9eb143d48b415fa35,0xa95567d21ac88bed5d,0x64aee149e84d7858a9,0xf5ce94d5dcbb157d2b,0]) (by decide+kernel)
def stopd6_18:=stops 40 [0x7ac01dc3d62fa00ee,0x800ee08080075a4c1,0x5f401dc3fe00ae1ff,0x1d81f2100075a581,0xc3003b86c4015c35e3,0x6f802b85fc2003385f,0x17e00ee0bf1b100772,0x17e00ee0c17e00e60c,0xc01c1240817e00ce08,0xe138ec08300704b030,0xc0384e490070147700,0x380a49a10601c1260,0x40200ae2010800ee0c,0xb1384015c106c401dc,0x77002032b860030f3,0xc77240950077080950,0x87756095007704a804,0x52cee2db005704a803,0x6b0eeac0052cee0400,0x29670ee0029]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 183 651 [0xc1c385694d5dfdc8c6,0x7766208c44c35b0d6c,0xf9ea416b7a521c910c,0xf6f622ab67ce30aa9c,0x4a6b56ff6fef1daa6d,0xfb54118a3befa949c2,0x4772d52f7d75dcf922,0x618efbeb35bf2455b0,0x7935bede4d9667eb59,0xaac495b327e51d22b,0x2219af208c44cc3125,0x4eba4d9d7ebf21c97d,0x661849585889b218f2,0x2ac9bda97e48a9c97d,0x6b26]) (by decide+kernel)
def stopd6_19:=stops 40 [0x8314004b040c50012c,0x314004b062800992c4,0x444b062800712cac,0x4342b940088b12c04a,0x6a5000ee1009400499,0x7728c85728003d277,0x494003a94202b94004,0x800622775604a0024c,0x1c589328002b2772,0x830b295ca000e99dca,0x94ae165385f561652f,0x589dc1800589dc105,0x2d9a5f058b6597c100,0xf240b12f8405897c16,0x5897c182c4ae0b14c5,0xe08162570589c2fab0,0x3cfa099801dc47e00a,0xeacc47e00eacc01b,0x6cc]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 220 665 [0x7cb24d92acb16bf5f9,0xb92b86ba72ffe48df3,0x2b765cb595dbadceab,0x4aea626273989abdf4,0x626272d6edd6e7471e,0xe5afdaac67b9f73e97,0xcfbebbd2cbfd70cf4a,0x8ae37cdf0ad89898ae,0x948fdf488a7a11d739,0x77f2cc4d5c24d9f73e,0xff2ff66a93563c9d61,0x14d7b305675fbed632,0x5ab96bf5f917b164a1,0xb9afa55b30cd7c71b6,0xd7d19af2af2cd926cf,0x76c5a222e75458f38e,0x38f8f235befb5619af,0xfb92fa31c335f44637,25]) (by decide+kernel)
def stopd6_20:=stops 40 [0x506001167504cc00ea,0xae00da25f04001167,0x4e1ec18005e9cc4f20,0x9997810005e9dc002f,0x1e8106186004b000,0x1a17c33a3001d812e3,0x1018600498004897c3,0xc9020c0087141800ee,0x990e1990bea43001d,0xe24c3000a3b820c0,0x418010e0048e5f0618,0x46003b830c6003bab0,0x18012c083001c43820,0x3b020c3009c9607c84,0x3b820c8003b820c04e,0x9277126802b820c00a,0xc0126004925706004,0x405f04b86007304182,0x3a0801dc0092cbe083,3]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 260 549 [0xa5aafaf1dafb5919af,0xeb35699647efd0ad07,0x20ad4248863b87b06b,0xb80ad817d2208d9e75,0x82b80c92267c2b5015,0xf42b90c59f3b057208,0xf3d7d209e917be94bd,0x55602ba1efa4118a59,0x14c836dc614988dd8,0xa681a6c2bb15742ab,0xe0f7ef320ab04615e0,0xb66a7615688c8c3615,0xa7615708cb371c6c5d,0x6230a5446ec898ab65,0x602af015202b471853,0x4a0a415b0cf0ad0056,0xaf4111bfef30ac005,0xac4054e082a6014e0,0xdef30ac805500adef3,0x75df0aa4113056e02c,0x3057e1aa454857c19d,0x5820ae0b0055d0a101,0xd60e90b083bbbb3110,0xc2539d5f5216785863,0xecbfcbfb427265fe5f,0x2c409705801c162018,0x5717d0b042521058a0,0x5d21085860a242c60,0x70416280b2011242c7,0x54d382c]) (by decide+kernel)
def stopd6_21:=stops 40 [0xe41025c01dc20600ba,0x4b9268039840c25c01,0x400626730409700730,0x600746770418074770,0x1dc8f23f0400746770,0x443f0036997c1086c0,0x802b8405d803d82ec0,0xbb007705d8600730fa,0x88007706d808876040,0x80387706d804c7706d,0x7c017c18044909606d,0xe1018048499a482f8b,0x6908764905f140120e,0x5483b8b84015c1002,0x809077060072424c0,0x38c015c1001c908704,0x10a9803b8212e803b9,0x5443003b854c02c3b8,0x30568088960a8802b8,0]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 219 710 [0xb99539aabbd38e75d,0xe39d76a9a0b2450592,0xb2c15c5485942aaef4,0x29bb9c5f56b4a42a0,0x33e7384e49d6112165,0xe96638550f54d0596,0x57f572bf7042609af6,0xcd01e12dff8fdff08e,0xd10168060b3c059c02,0x2cd0cc5f4aeecfdb42,0x4baf67e9b9f5485a00,0x249484a9cf30b380cf,0xafd785a4182cd0c109,0x60b501305a602d005,0x4059c02cd1b5bbe164,0x7eddb05a602d6010b5,0x5ae2b30b48461678f,0x47bf6ec882d6010b40,0x5770b504616988f0b4,0x9be35b2579f5f42d71,0x9717d66184cc1640b7,0x6c89ada9c5485b0092,0x41482d9011c31d0841,0x64456cce0b680420b5,0x4e0b]) (by decide+kernel)
def stopd6_22:=stops 40 [0x4980441477100110ee,0x110ee8880be0418044,0x1281d810044a0965a0,0xe4e500570088e8ee01,0x77540028ee0800a54e,0x5f04009d2772738400,0x68770200d0f6003ba,0xe683ae5f344eb2f820,0xed2f893da17cd0e74b,0xae04d0b6683ba5f344,0x30aa94c90554ba08d0,0x6020e5007a041552b8,0x2240010a7c040e5007,0xd040010a76060010a7,0x490406009108003027,0xa926a007d241008026,0x7c521000ea48104004,0x80cb00790809300]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 260 730 [0x697397fc294e4ad577,0xd5dcb1158eb697ad95,0xb7ecc71cc9cb327e9f,0xbbb2c615e7a8725cfa,0x7973f6ccb694ddd9b9,0xf3f218f2edd7725e37,0x10d7af9f9e1d056873,0xff8cd916d349a75ad6,0x5610c7fe4218ffcd78,0xe1f359b239adfed5c,0xc71e63cc63b1c61c6b,0xb195793e3b58f258fc,0x20e1e36ae3c8c2af5c,0x5aaefb90a4f421f7d2,0xacd6631d660e15fbed,0x68abc9f1dad64b1f9a,0x441c3d357595855eb9,0x5645bce3cf3cbaeb9c,0x5cf35cd35eb5158470,0x3ec6bcfb2aeab3ce3f,0xb8ddbba8fa5795956f,0xc6b2c7973baeae28db,0x4aecd5669a39d8565c,0xacd7de69a1bd6]) (by decide+kernel)
def stopd6_23:=stops 40 [0x4060131220e71000ea,0x6a0130fa100804c4c8,0x182b4024c104009895,0xa08048840601392610,0x126101800b3a442030,0x24c20800398406200,0x98406001be93421018,0x73080028e6101800a4,0x3d84059823db50600,0x449908240802642012,0x24c08007d9ec20100,0x498a020073080440,0xae2816a00ee08201,0x12c95c50012f9dc16a,0xb896a007d006d52f80,0x97c135003bb505a803,0xa07711e802b8036b,0x2bd2ab8104004a84,0x401dc1041000930410,0x10008d9dc102d]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 313 773 [0x2ab3492d54de38fdfb,0x3aeaefb0c2017d860e,0xe58fdfbccbec2b484a,0xc30b018500c2416aa6,0x84048612030719957e,0x3090ebb1f91ac30b01,0xf1c647736aee65acc8,0x61a3da5213d86182a6,0x61e0b410dd25a0c380,0x61b2e5c31009aa0998,0x980c4826b3fac31114,0xe1cffc3bc4d7bda18,0x870c58062a0aa69dad,0x8489ad290c60062e03,0x5976f3c31301c31901,0x43418d8cfcea831a1d,0x3559ed659b0c70074a,0xc7406260310195956c,0x4386262a831f018f00,0x226aacdcfcf785af73,0x5e7dbfcfcf2a5a7635,0x2781af6b73f3c30a11,0xaf3cc30b11f0c80675,0x218e80c6c556618587,0xea16c3210144dc7e84,0x2bd40d86460ffc3221,0x327019300c940648,0x83291e9f6c32211865,0x843240195842d86542,0x480c947a19603cd9ff,0x10c8c064233c32d019,0xa01938f7d2a1a75342,0x32e01e89b675b08432,0x660032f15778fa761c,0xe6f37870fc31f1e948,0x19880c80070f1ec125,0x7f1f8f8f0cc4066412,0xa769d2d084bd316bfd,0x8d86681833315cf5f4,0x866a2eb28d9314ad23,0x66003370eba19b08f,0xe19c0a0da19b80cd45,0xce0547866023]) (by decide+kernel)
def stopd6_24:=stops 40 [0x2b84d4015c0046cae,0xe28fc11e38a5f2778,0x8f13500772408f007d,0x401a12a0811e00ee0,0x62a1001dd480683a92,0xa8209a803b8c54015c,0x9ec01224beb8100684,0x97c1001839dc080183,0xc006cce63791f801bc,0xc01b64be08006ccee0,0x57006db2f93c4015,0x898401cc01b74be4f3,0x12851dc1098401dc1,0x941729105386012922,0xc02524c4004a398300,0x2851cc1804a1493420,0x404a39820201292601,0x13d4ee080251c49820,0x3a50800ee080]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 176 824 [0xb35196955f90e1ebaf,0x9aa6c8c77258c3d566,0xff8e3628738ed52535,0x71e4b1e4b9708ee63b,0xe611dad15645acdffc,0x11564c50e71d4a46ba,0x20ff72cedda57495d3,0xc8c707c718579ddbb6,0xacbdfb2c7c2388929,0x383d8ab9ce1bfbf71f,0x6ff6fe30dea5eeb9ce,0xf7ef29aa38e4e7d253,0xadfa44870f559e6d5b,0xcf2a42b2dbedfd7bee,0x6fd210a695d6b22dcf,0x15cff1f621ac93]) (by decide+kernel)
def stopd6_25:=stops 40 [0x89f200ee08013dcee,0x4a115498210012926,0xcf9dc1800cf9cc10,0x81ac004a800ab97410,0x1d386007752b000ea4,0x24d6000a3b88580077,0x8007d58405f020d600,0x96002556ac003b895,0x20036d3f2c0074775c,0x18136d3f000c0a63e9,0x3027706003027700,0x5520098ea482465d04,0xc908003b9206001729,0xc9dc62e00ae480051d,0x300498018c95c18018,0x880be2630c00e64808,0x42630077520400ee4,0x1dc9003a3b9200a077,0x27d95d48c5c0]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 151 835 [0x53ed271d4a6dfa6929,0x75742bcf3e7acd5d4e,0xca4255e7a43e63aaae,0x6dda4ee38da8c6e42b,0x19bf6296dc69ae6c4e,0xc7c787f87fe79d5d09,0xd29ce8a382b8ddd63c,0x94b2423a6b75e63798,0x18ea91b52373ca9ae6,0x319e917bceae97f97f,0xd3b0ae34e421131fcf,0x74b6a9298fc7ca998d,0x1d1f1f4ef341d3544c,0x6654b5521]) (by decide+kernel)
def stopd6_26:=stops 40 [0x412600fc0c12600ec,0xc29a00ec0812600ec,0x830a00e60829a00ec,0xdc1961801cc4a200ae,0x832c94401cc1032c01,0x839c0263a820658039,0x800aba63e839c1003b,0x706009a62559134c3e,0x12a1c900570e486007,0x3b8800987705386013,0x85f020c02624c0054c,0x1d4c3b8900987d209,0xf8309195c1048d31dc,0x48cae123585f021232,0x60190ee099131dc10,0xe5f646df2f8200c877,0x224697d91b84bec88c,0x22c2f81642f83642bb,3]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 228 770 [0xd3c069c2b592fb71c2,0x4e19a706a209c1a800,0x900d385646106a0083,0x77dfa1a98f663a441a,0xa4e3b541c39c76beac,0x938efb4e7844e7dfb4,0xa7341086a80a919ed2,0x500448d7efda5271da,0x8ac754d05631df690d,0xa0d5c06ac23186e1aa,0xd5406b00358119539,0xe5fee3a5af71868823,0x4e11c694bbd86b225f,0x480d684690e1a58f43,0xcf0d4c069e034a018,0x43591e86a0030a01aa,0xc1292fe86a2035b19a,0xd6c06ae129cfd706a,0xa1feafa43fa1a90487,0x5e01ae80d70163cd63,0x35e041ae08dd972cc3,0xf87fc61b00a906be08,0x8d25cca41b080d7007,0x9c6ef3cedb9d1bb724,0xe318e0d881730d8867,0x97f986ca036401b188,0x308c3651186c623771,27]) (by decide+kernel)
def stopd6_27:=stops 40 [0xee084ca00ee0990ae,0x1477100098ee2670c0,0xc80be0418026498026,0xa8026a0775a0098ee4,0x400982bd2ab8100264,0x83129803a802674770,0x8ea43003b83002833a,0xa1056803b83002393b,0x82b401c4982b400a3b,0xca1801dc2520051dc1,0x68671d81b21801dc5,0x3001538ee840271dc0,0x398364015c1801c9c9,0xc00ee007271cc0804e,0x228ee0c9fa00ee2850,0xa1cec0c36e00ec0034,0x3fcee2e30c00ee0c00,0xee1410028ee0c01,0xc01260a70028ee0a72,0x53820]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 239 264 [0x86c61ffc295198ddbb,0x8c36301ae00b471fff,0x80d7806c8035d01b48,0x836601af88e32e61b2,0xfc36111b06c0189ffc,0x2a423aac13d099b3bf,0xb486d61331dcd21b50,0x54848b3c294e79337,0x80da81be6fb889836c,0x15f4dff7986da121b5,0x8520036f0c1492436e,0xf0d52f7d0a43700494,0x98999f20dc43047436,0x7c837001b70b793388,0x602248db1be52f4df3,0xf8ab057e1828e0cc11,0x8b47bea36d27acc15,0x4e2757d0b007be917d,0x8837eae37fd08ea9be,0x485b3d8294e7a5241b,0xc0e72535277d836c09,0x84cc75c90dc824f430,0xc294e7a430e1ed21b9,0xdbf0dcc06e41290a73,0x34219f41d341ba00f1,0xec21bb80dd806ea33c,0xaa0dd467]) (by decide+kernel)
def stopd6_28:=stops 40 [0xc00b9cee2550c00ee,0x2570c00ee2e90c00ee,0x282e4ee20002e4ee,0xd860077020c002e526,0x1671477063ab007713,0x3b03202b8300407700,0x1d4180323b0344300,0xee0c0021ceae418,0x4000a3388001477422,0x88004077062000e24c,0x23b03448003b08202b,0xe44001dc0191584003,0x5100010e77722000ea,0x4b08007473100010e7,0x81848401d908309080,0xc0043cec84180087a5,0x81060093420028ee0,0x83003893420418020d,0x506f9dc1800ac9dd0,0]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 313 886 [0xa734d74870f490e529,0xe630fc3f0a72949720,0xa72359577bb6f76e79,0x21acf0a539f5b5b26c,0x5f292e5d250e9d8da5,0x1d2e9ae3125c27a5d2,0x4fd3f7729eb8bee52b,0xd53bdb4b5795a75faf,0xf3ca7339e973ca729c,0xa959bfda72998ee69c,0x559d6b5bd735e7a6bf,0x1baa62b4d57597f77e,0x34adc5cb9bf9bf953d,0x6be870e5eebc972fef,0x924955775d527fe94e,0xcb4becd69609ef46ea,0xca6ba729485691acb8,0xaf9c1b71aebaa7bb69,0xbafca53f4fd3af999b,0x5b92da53f4fd3af69d,0xb769fa53f4a56da371,0x67a5c55a90e9f0de52,0xe9f0ddd690aca94ac,0xdb48569eed85675c69,0x6ab2a4ab19ec698d3d,0x1abafcfbee49dfac4e,0x8abb057e8d75f7c363,0x4ab4ad9d91afab78eb,0x2fb91af235faefddfe,0xc4e7ad29ca4ab2a52b,0x124dbca5252e]) (by decide+kernel)
def stopd6_29:=stops 40 [0x7037d26002837cce,0xc00520c08300149306,0x487a7721a801477020,0x45da77001d31477001,0x475a77177801477001,0x4762771d7801477001,0x47667713e801477001,0x147713f801477001,0xe002961dc0800a3381,0xea0b30c570014b0c,0x83004983004475120c,0x1024c1660831cc1660,0x3004981064073020c0,0x60091120c00e62408,0x6008926241801c4481,0xd200e6041802248810,0x82cc01f416680be0c4,0x8905997c1664001dc4,0x8f60b32057120b32e,0xac166]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 296 923 [0xfcdbede75a5235a729,0x4edd7dcfaa5ab4b576,0xfcfbf5b5ebbd2d2089,0xd4e7936edcf2ce30dc,0x8ddbf3ebe7e5ed6e32,0x7b7bee7bbeef856d96,0x5d8379f921dab1bb7e,0xebab6f254912db7f9f,0xa573654e7cbfcbfa73,0xa521ca9cfafb9e958d,0xa488eb49c24a49369c,0x569cd67b9e65d59a5f,0x691ad331dcd39a6b99,0x2a7293dc3da18f259f,0x3d3af292ac8bf2fcab,0x8d4e523597289ca721,0xb79a46388a816e79d2,0x21acf3b0de7b5b2a5b,0xc2b99e8d693ad2b5a4,0xf39e7aeb7df5cef73c,0x90d729af4b6006e73c,0x739e6977aef4ae09eb,0x3b6de64b34d3693eda,0xc7e3e95a7275e690ff,0xf7eca388bde7ede7b1,0x525eab487927dfbcf3,0xfd7cd0d24bb9ad334b,0x936a99a9a5f4b2ed29,0x9089cd7d4e5394a4b8,0x190e7d9b5a926da53f]) (by decide+kernel)
def stopd6_30:=stops 40 [0xf4102ccae0816608ee,0x4077004480fa240101,0x9202f8200407704e80,0x1202e91202f89202e8,0xbe080901dd581203d9,0x6e52f9037197c8d280,0x7c81ba4be6e7405f20,0x4405704ea02b9bad01,0xdc488003b8900447d0,0x2b801bd97c11a0801,0x88003a821200770468,0x682009556240802644,0xdecfa08481004a8904,0xa00ea2400df4fa2400,0x820077042400ea2411,0x80224a88004477082,0x2008932200111d420a,0x8080224aab0]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 222 954 [0xac3ea494d48a94fc79,0xaf5b4b8720e1d290fa,0x33d0f0f4877e26b731,0xa90f04243c0094c56,0x2524c343c3c9868784,0xf147a90f1057d0f0c,0x1a54878803c1041e30,0xf43c702f4974a32d46,0xd0f2417ad1a1e40497,0xcd7ada1e5c3ca01e33,0xcc0f5d079612919ece,0x561e924ab43cd0ee83,0x454928d0f303b0efc1,0xe6da523a876bb77efa,0x34a97697741e3c3973,0xd079e027a1e70afb35,0x1ea43d009255a41b4,0x878006b0f4807a203d,0x1e080ac946a43cc094,0xc2d6eddb56efd71534,0x96a5271c1e982bb0f4,0xb96d7a9a57644363c8,0x784234a43d4044b6be,0x690f1e54924da0f2c0,0x1924d0f2c122d0f544,0x16c7e3e1eb02a43c31,0xb2a43d7033d8d31a49,0xc411c7c3d901ec0f7e,0x2a43]) (by decide+kernel)
def stopd6_31:=stops 40 [0xb02002b27b040088ea,0x3b2d02007302111007,0x1260401d1cc08032,0x803d01003113dab022,0x993d810021d3d81089,0x820073000992d81000,0x3a4983342020093061,0xec0800c44ee08080,0x74ee0800c6cec08226,0x10077560140ee08008,0x1dc1860140cee0c350,0x9f85e20161f9694140,0x1596ed3f0bc400ac,0x2b270f6002b294a77,0x422200ee0800564ee0,0x2f929d617c412b0beb,0x44401dc4123f00209,0x941c01dd68c7401dc1,0xb400e1cd6802849dd6,0x80074cee]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 160 986 [0x4f4394f721fed52b1d,0xa5345b4d26cfb69d79,0x275a56bcad3b5a6896,0x4f529ca7e9fd525735,0xefa1af9f75fa15843b,0x5996d0b792e749e843,0x8d08739ff9fe35b57b,0xfbe996d0b79f3e7fa7,0xe12ce10a59210b57b5,0xe7099b3e7f7dab575,0x667c2def32626c9107,0xe2f0ad85e596cb9b52,0xe3e6bae1c8a1d88bbb,0xe3f39cd671cec2b21a,0xf9be9287f72558720a,0x1f56a7f90426]) (by decide+kernel)
def stopd6_32:=stops 40 [0x2a1600ee084d200ee,0x48003b820402869dc1,0x71d24c00e503b820,0x20cc803b801c747304,0x2003b53a820cc803a8,0x204a804b02002033b8,0xb73bae04a803b83e4,0x4ee0cd095007704a80,0xdc1f24001dc12a0045,0xdc1143c01dc1f201d1,0x581035c01dc1144401,0x75c0140ee08005be82,0x706680a077000b7a07,0xee0d7005700115a07,0x8ee20005bcee08a260,0x12a0801454ee002dee,0x71013700775c0826e0,0xe040016e9509b80747,0xeeb801d1dd708003ba,0xee0876e00e608a2e00,0x840a00]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 162 998 [0xf2e2e5dcd6ff7ecae6,0x4a7e9f94dfca5dffbc,0x3466bea92937cdf0f9,0x5249afacc91dafb4e3,0x18d895469471b165d7,0x2a6b24966cb10598b2,0xdbc8b7c6ef8d262dff,0x9ffc8998369332569c,0x244d88b58ab6260ad8,0x36beb357d609ad4d35,0xb3553b5dbea92e9a89,0x4387cc71f94a4eb624,0xa6925e36b31d564dfa,0x5db4b41c39c7531f8f,0x152]) (by decide+kernel)
def stopd6_33:=stops 40 [0x2dc2bd2a0840a00e6,0x82bcee20002bcee080,0x2dd2c09902dcee00e,0xd2c0827200ec082720,0x82d200ec082d2002d,0x20002dcee08a3200ee,0x6042080ee0016ee8ee,0x2068803b0206890009,0x400c8ec08400324b0,0xa09c88004a82720077,0x82100010e9504e400e,0x84003a4982000873a,0xa1080049821000290e,0x81c01dc1001dc9dc19,0x2e8ee0800455d24c10,0xe8ee20700e8ee002b,0x228b708a3a00ee51b0,0xc0c22b2f0228f95e2f,0x3f067808b3e330cf07,0x41f0206783e06780bd,0x19e3]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 211 822 [0xe5743ee15496b231d,0x80921f21f980fc8469,0xfc0307e80a30fd407e,0x3f701fb0a0fc00c2a0,0x50cd79683f5152b488,0xf43f601b180f4a6bed,0xa1fb8fff0f0fe0469a,0x7f803fb01fd00fe417,0x3507fc03f90490ff40,0xf42c7690cf6a490ffc,0x9100827e2008100007,0x5d7aa0db1db63b6ac,0xd21fc00fc807e203ef,0x2bd6870fcc3327e94f,0x44031420000ff807f6,0x88aebea8cd591aedda,0x4507f8238fa521f9,0xbbf77f54ac75220201,0xc080403ff01fe82cbf,0xdfc4050977e2020100,0x280e40072620f9026,0x1c80f440601c3a522,0x91328ad10207a1c407,0x115f8814040904115f,0x6bc115f87c3e11c13c,0x288d4e9c4090ef793d,0x3456840c09c40b057,0x6840a031c2070aa7e1,5]) (by decide+kernel)
def stopd6_34:=stops 40 [0x3f010cf07e0619e0fc,0x5e0f2101bc1e410678,0x1bc4e3f0208f07d080,0xe0517c43c17de27178,0x8fc0883cbe041bc1ed,0xbe1a3f05e78705f107,0xc213e0bcf0e8beb5e0,0xb2706022db1f1bbc17,0x27060636d09c083031,0xd860636989c243031b,0x861d3985acb95c31b1,0xc8acfc5c3022ce9ccb,0x2d67c85e8b597a305a,0x17a768c16bd07c8818,0xc0913e4c0ce87c2e18,0x442e187c980912e4c0,0xc880c6062622170c3a,0xa18187]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 231 500 [0x200840d149ddc40f19,0x8220b59a2e794e9388,0x6041211896840d1188,0x437e63110506718882,0x358882c04121110540,0x2bb882229d92888243,0x82f0830063b24420b8,0x92771048545dcb220c,0xf3cca3110606484131,0x2b8410020d0c88280d,0x29a65f155f882c082b,0x88360a934ca2bfcd47,0x41c02048a9b8c753a8,0x420020f810783083a0,0x108441c1f108408140,0x21020f02ab1cd108c1,0x639a2128ab3b884804,0x72afab4cd5704f31cd,0x9c084c18409021207,0x4e2050cfc429021401,0x7041413a710703bde,0xd0e61070269844e213,0x2b02150109c0816041,0x274e206008e10b0384,0x54c42e0216818e082c,0x43820c1b5a69f842f1,0x218810783bc218010b,0x4e9c42e09c42a011c,0x41a040d09a613c219,0x7041c020a0218010bc]) (by decide+kernel)
def stopd6_35:=stops 40 [0xc9820d187c943030e9,0x46570cd07490898186,0x878d23030f94810c0c,0xc3b432e18768c2981,0x31bbced5c32f1d8117,0x1e630ed5c1ea30ed5c,0xc289305e825c30ed5c,0x5cbd182925e981838f,0x431d0fa0463a1e4306,0xd62012e3cc4065c718,0xea71885d78ea082171,0x5c71885c1e675885c1,0x2d5105d883bb2cc402,0x4063139311018464f3,0x32106051e6208183cc,0xcc4021493cc4023039,0x1f679826059881492,0x501183cc4187079823,0]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 245 1055 [0x1388501c21984e9f2e,0xe10d05085208b69a61,0xb231c21a00959fd6b2,0x2b3fad65d08b6126d6,0x545ad10c052768b9a1,0x4afd5fd084a0a59295,0xb210d81086a2843104,0x2190a6610dc086a082,0x1b4e9388700a984360,0x936c4380ef64db8f45,0x841a21c82e750935c9,0x75d6ffac443a054cae,0x86023110ec04745ad,0xd8b1a21e810f05504f,0xd10fc0878043e19c1c,0x3aae88802221e08c56,0x215cc44119d5086206,0x8821d773110c16844,0x545f08642311110047,0x8a0442118888c04451,0x206798886044711888,0xa11888920445031311,0x4b2a65f6312cb2c444,0x10634ba2e0d6c6354c,0x22d887620b6926c44b,0x4b483621e01130414d,0xa04391f58896043d10,0x997f5889c044805889,0x4500227888874044d1,0x821b1888a2043e05cc,0x756588722e7b0d286f,0x20d10fc6d621f01128,0xce076c]) (by decide+kernel)
def stopd6_36:=stops 40 [0x3a82143075940460e3,0xc176502d4c1d650c34,0x302365d881972ec8f4,0xa423f1168ff48324bb,0xb432e9c768cc879976,0x9d70a2bc82e2bd74e2,0x9798feb8717c0832e3,0x769715e5ae3fae7057,0x424ad5ce8afb81171d,0x2b83d6f15db9715eb8,0xf2c3b812ebc77079de,0x715b95eb83d671daba,0x5825c1ea73ae22d2bd,0x5eb92d4af1995c1e67,0x8715c0970e3b9bc571,0x2e1a32b5717995eb]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 194 1102 [0xf58e4a995c2290c973,0x3671c22a07444530df,0xa23c4551988a40238e,0x118b4b8c9a22b0888a,0x2e6c5edfae306c4453,0x5628dd3a566c5ad4a6,0xe116055d2ab4884570,0x68936ea2c22c82951b,0xa3111604a4d24dca6d,0x945a22d08b1a1f28b5,0xb15b48364516348b61,0xcac44cd27b6a351941,0x5c09093a888b60a934,0x56537738d36452ab44,0x5988be045e022e8ad7,0x2e8adae84600465b38,0x195d3b118814846102,0x553b118c108be0845d,0x19415d74c22e021190,0x1178135574cc422e81,0x8c00a31116008be26b,0x69d44466042308a8d0,0xbb6233811883d66f9e,0x8e118c356423102b8,0x4d3]) (by decide+kernel)
def stopd6_37:=stops 40 [0xf2ef3079976b8b5caf,0x411fc325484be0c923,0x1f8324717c192289f4,0x4fce1192f510c7f6f3,0x6271ea1b260bd14232,0xc5f022412dd1147f04,0x1c5f2238fe5563f988,0x5f37a8fc3883cbe149,0xad1fc52483cbe09d30,0x8a5f2248ff703ccbb2,0x8c7e44b1fdbdc7f301,0xbe1631c5b0b18a2dd4,0x5f40bd31f1f84bcc7c,0x312f1a52bee0979762,0x8fe26238be10084c4f,0x37c]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 100 1124 [0x31eb59a3b47cd8fdb9,0x3408eda5717d8f1e36,0x366b665b8e5be8e9a2,0x2b8ddb31bdac46811c,0xd18d5a54c6cd11a407,0xd6287cb6d37587cb6f,0xe5db29b9466d30dc68,0xba6ab11ac0788d40a1,0xb6d18b446c0128d9b9,0xb699ac3e4b71836a89,0xa98b9a94c5ed4e38e4,0xd8da2c6d49d762d686,0x446d11535a2d6d5456,0x114b]) (by decide+kernel)
def stopd6_38:=stops 40 [0x80c79a268fe262e0af,0x4106d8558804698558,0x156409f2d9105d8558,0xc6f055820c6ba278fe,0x6e09f0ab1c4f055821,0xc75253e82add13e15,0x790031cfc277785f3c,0x8ef431cbe48f031cfa,0xf84bc31cbe3210c72f,0xcf031c2a4fa1a50c72,0xcf031d61bc09e0639b,0xcf031cd1bc11e0639b,0x7cdfa18e5f063b7d97,0x8fc4ee18e5f0638cd9,0xc0831cbe0c18e5f13b,0x345f040c72f831d617,0xa827900f560f0b90c7,0x11e4037413c806]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 111 571 [0xbc3846e198e446d059,0x2370f7be5767de11,0x5911c46446e19af847,0x911bc7b7275c846e15,0x123c88e002b7384721,0x9d188ea3d88e804730,0x8c4730441f0ff5651b,0x917251b8b31c623a82,0x3b29d388e81d98caec,0xe4d311dc7bc23b04de,0x8ec88f00ae11d439d,0xb8cbbde717c11c23b0,35]) (by decide+kernel)
def stopd6_39:=stops 40 [0x2ed204786dbc8068dd,0x786426bbc5232fa93c,0x4cf7940bd7863e5f02,0x52bc69466cbe08f069,0xfdbfc7f0834a57861a,0xef037c9f20f09f4511,0x8b0d77838be0419e1a,0x7de0e27813c1c6f027,0x11e1a33ed3c27de382,0x4fdc08f0db08f281ba,0x41303c78ee784fbc74,0x6823a0a01ea1181e3e,0x8f5806465e82807872,0xa1e3e81743c796e807,0x41ca78f1e878d1f413,0xcc41e1479882078f30,0x408e823]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 113 1145 [0xb197de7f15b62c6a79,0x6426b5618cdad15348,0x37dec848ad1836318b,0xb8befd14b6a87ff315,0xb08ecc50d757db9c75,0xcd89db1436a296bbdf,0x6f5a613d495e6256c4,0xc6256bd6133899b92e,0x4deb4d8ab8ac2bf7ab,0xe27695d14373576631,0xe35f4ae8f1e31cc729,0xecc74af313b6286966,51]) (by decide+kernel)
def stopd6_40:=stops 40 [0x11e0fb3cc4023c3932,0xe32808f1e620f383cc,0x1a3ac2143c75940478,0x16a78eb28d0f1d450f,0x47a78bb287897ceb28,0x97620f503e490c4176,0x7a81f22371e3ccf08d,0xa3fa298fe48a08b748,0x63fb808fe7a317c8a,0x38be11d0c5ba2b8fee,0xbe1ce0a5f22c8fe23a,0x7071fc118496e13a78,0x8bdb87a81f210c7cbe,0xe3bf345f22d8fe1ae7,0xc247f3bf1f8c8cefcb,0x1830e5e1e0c52f9]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 111 1154 [0x15891023936c48519,0x1b143493655bf7c486,0x409102ae121c462e89,0x112282789da9cae122,0x48c0e12243c7091623,0x2382712302712344bc,0x478889ad11b448b111,0xe216c5848a111372c2,0xdf440d885a24588f94,0x6d961cb2e1e6965c3e,0x4afd1871b0eb59a6b2,0x5936d21cb2e1c695d9,0x478869a9fc36d8f1b3,0x6f965e2451c70cb622,0x153af822bfabbc57]) (by decide+kernel)
def stopd6_41:=stops 40 [0xc2b420c397c0861cb6,0xf8af05f8b71d91fff0,0x9ff0ec95ff83b4ae09,0xf096e0980e3d817e2,0xba603061cf81c11fc1,0x3e81301873c85ec61c,0x2e41300e53c4230187,0x80c3c587e1874b0387,0x826110f16030e1e209,0xc5db01d92ec230887c,0x30fc758261f8f317bf,0x7e1d93ad87e0ed3a82,0x8c130fc718bdfe2ad8,0x5d9ddb02cc1305273,0x7b6038ba6028bb45d6,0x40c11660980e3c8784,0x1301e13cc]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 345 1168 [0xa58fbc54cae9ffc973,0xd7c9d3d40721966889,0xecf3885b3fed1134a9,0xf1aca1bbbcbbde88db,0xd79e63f25ccdcdeb2,0xbd1f153f7b39e615d3,0x122b585612edad658f,0x29e08afeaee59b891a,0x4e9c21be236bbbbd53,0x236e4b99629a658953,0xce236c6354f254c23a,0xa9caef9ac63d53afa5,0xd823b2cd54d982799a,0xe94df1e3d53f7998a9,0x1e3fbd54e3c7f79319,0xe086fbbeeffbc6f9bf,0x885b9a9bcbe77ddf29,0x50d87db1036bef7dce,0xd0f89db16379be1e6c,0xbb7797663133539c3a,0x3ccb2f4ac63a286bbc,0x5acabcf2ef39c7c7e7,0xac4b1e54d3a729bc6b,0x534ebecd730acb14d3,0xe694c4a98c534f314a,0x53afa5ce294d53f7d2,0x9711b7de6891a3225d,0x9e79ccb2ba3e75f4b9,0x97d287ed71897dfafb,0x5e69495659735c74ad,0xcb12a6259532fb1896,0x1148d71178bf2b0fda]) (by decide+kernel)
def stopd6_42:=stops 40 [0xf3080981e608784b3,0xdcc0b3603825d84607,0xb1ec404517708404bb,0x10404d1d620238ba70,0xb10f52271f41129966,0x459e210e84af0415,0x40887a82811072680a,0xcc9401c7904b8e2db7,0xc59ee297807a8270d2,0x1db21f2e94a47e1db0,0xe21f3712f94ac87cba,0x1f345f0421f2f9c3c7,0x2f8229695e1076cbb2,0x5e68be088be5d84529,0x73822191c7b2978fca,0x95e1f22fa5e8d68234,0x17d34578be992]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 123 1188 [0xc48d8c7df09ec621f9,0x71137f06a53177e236,0x54cbaa75f4a6f9ad2b,0xfa5cd9ce189885b54d,0x6465440d22ac4b4d3a,0xee3c7af9934d7fc2bf,0x717d4d373aebf1cf4b,0x78fef57daba3b927a5,0x387daeba9a75f17ef4,0x145f1e39c7467a4433,0x6c3cd6879b0eb61e69,0x2b436d77c8a1c]) (by decide+kernel)
def stopd6_43:=stops 40 [0xe410c94af1addc68e7,0xa2bc7fc116e483ac71,0xc34769e08c6c7e0ff9,0xc4d15e362532578d78,0xaf1093476c21af2bc6,0x2f85fc713c2ff38bd1,0xa33c2fc3f4bd0bf1a7,0xf0817e5326785f8d89,0x8e2782fc717c10a64a,0x8b6c7c040bf346785f,0xe1b3c0bd201185ef00,0xb21b81ea8c23f9b98f,0x5e1009a2bc31b996e1,0x9d97c204ecbe18a62,0xbeac2765f09da62f92,0xaf42f880ce16e27670,0xf2f8a04a95e8c63f84,0x9509]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 65 651 [0xbee53f293107f233d6,0x29fd64ac51d19eb138,0x7129815c515fe6bc5b,0x80724d1c6c25382777,0xe039afb12987a39129,0x8e3922f7a235894]) (by decide+kernel)
def stopd6_44:=stops 40 [0x78659a328fff0254af,0x8a58e2f8b6ce16ee22,0x25e8c51d0fc14b7057,0x284c949418a0ed5012,0xa027cfca43141daf86,0xc5048e5efc18a0ed18,0x43d94447076a88838f,0x4a0e710a1c1ce0947,0xf4094ccb3501325b94,0x6c7d666d30facd61b1,0x4c7d2408b6c7d660c9,0x387b3c08b6c7d045b6,0x8f14fc1336c5e05eb6,0x734be09718d8f418d,0x7c506363b8245b17c3,0x6378844636378835b1,0x62f86146363d823c63,0x365354c7d123b]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 88 661 [0x7aa75a4d3192fcc639,0x9a635f93e4934f215d,0x10a7c0575c82b8f354,0xfa5cc2a31e8853e2bd,0x1c7733a254c625d53a,0x1bb9d1e3904f4899ab,0xf83773841d15371070,0x4403ee71084003ec20,0x3b908]) (by decide+kernel)
def stopd6_45:=stops 40 [0x7d0589e397c8d6d8be,0x5f36537387b586c78e,0x97c11b0589dc162a72,0xe34c5f241e32f840f1,0x2f878ce17d5878cbe1,0x1019b1ec39a3f361cd,0x6c57146c5f0804d8f6,0x8be6ce265f6a6c5f14,0x61b52f9b38a97c11ed,0x62da9362f9f364c7d3,0xef8d8be0cb6c5b0c2b,0x26c5d066c70f66c28b,0xd8be6ce2e5f36445d1,0x8c3272f0205b17c186,0xb908f1920dd187925e,0x316612f9861e3984cc,0x32f]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 76 682 [0xdc98aee2f2b056cd96,0x612a815d612a409501,0xb965c25607384ab192,0xb8d625680fc712b031,0xe7095e04ae02548cb,0xdabb98e3287e3b84ad,0xaf576bed712a8471d7,0x67a13c13d662b8a2bf,0]) (by decide+kernel)
def stopd6_46:=stops 40 [0xc22cfacc38bacc28bb,0xb2e460458639f43027,0x17612e3022cf113308,0x617a5e8458e2e822c5,0x793c9c2dd4ece16e26,0x5e96e17a28b7279345,0x29f8fe10217a5ba9e8,0xaf10183fce7e81fe5f,0xff2fa907f95e503fc,0x83fce1ce1fe28af09f,0x95e1861fe57b8c8fe1,0xbd0f9081fe7684087f,0xcbd71d1332f44cdc6c,0xccbd46f1332f44cdc7,0x3185c84194497a184,0x62a09e220612e30f11,0x88e697c086743d825c,0x304896e8e23f84]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 102 691 [0xd5ccd5f39d1b9defb9,0xaeb964e7bf7dca749e,0xac21aac9aaeb0e561c,0x2765ad9ab7ae2b2269,0x25804e13d4e9eb1ebd,0x4f53a78f1cbe2fb54e,0x478e5f17dad0962138,0xba7e88958029ebe847,0xaa0aec096402215829,0x7842f015e022]) (by decide+kernel)
def stopd6_47:=stops 40 [0xee280861ce08244b7,0x14fcaf2896e579418d,0x8607497c5061099da5,0xf187966e8478c0e937,0xfca24e16e305c4be08,0x186c97a44e18bd4731,0x979c5a841829c7a84,0x7145ba3a8fe10718be,0xcc312596e08924b709,0x274be24b1c5f081862,0x19d1c5f0e7212f820c,0x8ee3f8ceb82bdc8c7f,0xf310324d2cc2081976,0x2bc219397c1040c25c,0xf34bd1f5885e84543,0xc2efa16c1761a21eb1,0x207d4b70bb7252d]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 125 1196 [0xbbc896613f47217279,0xc0225a8f6dc789683d,0x625a808575112d0096,0xf8b438e3c883195c9a,0x6cd6c25b87bdaf8362,0x7b5a4425b82c737dee,0x9477b1a6f9be1cb38e,0xe96939ea6909701eb6,0xf47884f5e86d17337d,0x79da1d218c44b80584,0x6f2b5df77de66b3ced,0x4b51e827af2368ae89,0xbff12de36fbc25c02a,0x689741e16897223bff,0xef35aa995cefb5e0]) (by decide+kernel)
def stopd6_48:=stops 40 [0xb29ca05d96e20f34b7,0xbcb747f0dbe85f140b,0xe15e1b613e5f06d942,0xa320bd0db0812bc36f,0x57882e12dcb7c316e2,0x9905f146920ee285ba,0x3938fc11e1d320de0e,0xc15e2a638be171905f,0x153a076da1532bc54d,0x8544116e2a215a5e84,0x53f2207e8e3f22462f,0x7885e84ec42fa20e54,0xe57c40c52f91ec7f0d,0x53fa1ec0863cb608a8,0x40ba1e40ba07e9ec08,0xd8110e87b02e888f22,0x80ba1ec0ba383]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 100 719 [0x2154cae12ec382d119,0x4016a060b4805a602d,0x16a812e409741982d,0xf6ec4bc016b8f782d6,0x8afc3e25e08f12ec7b,0xb643105b002d805371,0x442db09f905b40ae0,0x1c812f405ca02160b7,0xa112fc097c048202,0xb98097c33f47de8898,0xe8c44c202608f78ae0,0xbec2e711897e3dfb08,0x44c41e0ba007130c04,0x102e5c2e519e2608f4,0x2e9026]) (by decide+kernel)
def stopd6_49:=stops 40 [0xba16c213d0bee940be,0x810729e20839471e9b,0x10729ea0839511e24,0x13290852e7707296a1,0x94818214f10cf8214e,0x9eb48214b94810214f,0x9eb0830429ea188042,0xe430428a3d4304286f,0x3101883e48ee040853,0x33e0df48e1080cf92,0x5067c71880cf852462,0x42a08f31009f0e4cb,0x620cacb304f83ecf31,0x82a4726420bdc11e,0x82081e6082a43ecf31,0x8d26a0c79a41028f34,0x79a410087265484063,0xb5177484023cd20870,0x10499e22030499e34,2]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 184 1221 [0x3f472184dbb6dcfbd1,0x1ca70db4e3fe3ff25d,0xe897d894f4253d0863,0x3e3b149ebaad894f6a,0x3c666ec35d76bd779f,0xbaed18ed3b0dad663e,0xdc9164a9848f0ae8b9,0xb56ec37245daba8bb0,0x5a95bacda8ad6ebb43,0x666bcd466bcd663a75,0x1c37cd571abaf31acd,0x188579af71885655d5,0xeee342bcc71884a2fb,0xabeb38ecf9dc6bbada,0x2bf3badcfbdc42b8c6,0xaaae76db4570d6ee34,0xae775bef65def57f7a,0x2bec957ef7c]) (by decide+kernel)
def stopd6_50:=stops 40 [0xe620944b3082024cf9,0x761ce2011e61040659,0xa61e62084c3cc39f51,0x10e98996a0d30f3102,0x186dcf110e261e620,0x65c62031e619214b31,0xc2059c51e64f62031e,0x65b880cc8f5101a31e,0x108c7b082028d70c28,0x208323d44068903d44,0x7104021cf311c881e6,0x84f51041c1ce4050cb,0x70c5bc2d418d710184,0x827d1479ea0c28d737,0x896a0c798827f14798,0x87110a642010e1ed4c,0x3a08f6043863cf6100,0xfa38f61029e38f6101,0x412043932101]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 123 772 [0xeaaafbcd17df84de19,0x4db026f0c89c4235eb,0x2700cc7226f8136864,0x5d9a2b84e2027088e6,0x3555ea9cd04f75f555,0xe09138c09a204cf05f,0x804d3192261348644c,0x467dfc4e419138c09c,0x13945644e302730139,0x462748ac89d004e719,0x2013a4644e71591398,0x350567dfc4e807fe27,0xe32c26b08e44d51961,0x79e62758c89d42b89a,0xe04ee0276813b07a1f,0x204f01ee3897c3d89d,0x9e]) (by decide+kernel)
def stopd6_51:=stops 40 [0xc2110e3c8402443932,0xf6104071ec083ec71e,0xe398a021c7b087038,0x39496e2010d39ec501,0x20fd39ca0214f39c1,0x920fb2cc9020fb3cca,0x1e6209383cc4122079,0x8e3245011e6202341,0xb44798810504799228,0x1c223cc4104479820f,0xb140488e3280911e62,0x6e08be4b7041f631e7,0x991ea201463d8ad411,0x280881ce0850cb7100,0x3cc438407b1404e0e7,0x39c4383cf3cc4382fb,0x808e72809a1ec10438,0x221339ca026873042,10]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 188 1215 [0x60675befd89e423e63,0x13c006bec4f305f627,0xdf62768cff627a03ff,0x4f501089de19c6bb4,0x9e404f10ddbe2d89ec,0x7010ac4f706f1f2108,0x113c06655fa3ef444f,0xce344fa027c8cc4f81,0x13f009f62a3b38dce6,0x344fe027e8f7227c8a,0x23366daee344fd14ce,0x813c46627f013f009f,0x1d7c280013f015c27f,0x4eb88a0222cd344f31,0x22850314ccb450211c,0x5ed986bb6d8da068a0,0x4537141009e43dd5d5,0xf21dd689f00eb0c635,0x7c89f423b2ed141409,0x37227a08e283014084,0xc6b141c09d005030cc,0xdc68a0c0227d865db1,0xa16e789f83d1141c79,0xffc5080276813f805,0x6d089fa2a314200a02,0xa01089ea05091ef3b,0xa050c0edbe4d8a1605,0x8ff771a282013fc0a1,0x7a22860143c0a1c021]) (by decide+kernel)
def stopd6_52:=stops 40 [0x72b2808e72808bf4e7,0x2816a08e72808be4e7,0x7c0846cb72808964e7,0x468773425f2f82d5a1,0xf905a97651a1a3b821,0x502bce247e0b50af2e,0x10a0579d7702143aca,0xeb3b8a6e29ca08495e,0x9d3b8a341d73b8a344,0xed3b893ca343b8a343,0xb42b8a341dd3b8a344,0x816ad0ee685fa57109,0xc51a12f9dc16ad0ae2,0x2857944b92b9a12c95,0x8a05a9d650ae4af4bb,0x472d2b8a05a8579d7c,0x95c51cc4af28e5e569,0x6a7332f8a1c4]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 182 1296 [0x3add0729587f9f4721,0x56c52bc87d14ac9361,0x863c387f61e3fc2ede,0xe8842f2362f2b4387c,0xd3a8e43445b62b6e7d,0x31ca64634de6f3af25,0x5d9311a537766e6eee,0x7245b766e6f92fedde,0x49b79f9e1f21cfcfc8,0xb2fd6db9d597b56576,0xd3f949795c4db76a6c,0x3fdbb7136dcecc7d3f,0xc6c946996d1aceb086,0xc31f1e1cab61c3e6be,0xc3c7e7965e6f3787fa,0xd6e26dd5d9e51b97cb,0xac956957d5d54621f9,0x34eb2faa75978571a1,0x11f3c8b7597a751c85]) (by decide+kernel)
def stopd6_53:=stops 40 [0x72df5046976482d4bb,0xbb82081e690e3f880d,0x9e61041029e7702d4b,0xe52f8808d96e208057,0x62370629ece6a3f881,0x2fb739b96e2370ad9e,0x51c72f4a2c7e13528b,0x9a8f395f704d4bb13,0x84797c11e1d2a4a7d,0xe587497ca921d25f14,0xa43a4fa4811e1d27d1,0x3a4be1350e92f823c2,0xc3a4be0e97392f879c,0x43a4be0e91c52f9ce,0xd17c103a4be2811f8a,0x823cbb08f73d2f83a4,0x11e38e5e84794597d4,0x83ce578f38e297c]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 96 817 [0x6123c644c51e13ac57,0x466398e7decc7228a8,0x1851604eeee2630149,0x52611c4c70997d898c,0x2389900526118a2e0,0x18a4e1dc853131c0a3,0xcc62940ac8a4e1d74b,0xa52024629406bffaa,0x58c52a0ebff22c6e7,0xe4a1fcc65cd63cc529,0x22940aac8a541dcb1,0xc55dff8a52]) (by decide+kernel)
def stopd6_54:=stops 40 [0x12f8f44d17c10a2cbe,0xbe73f1f8f447e3d33d,0x50a3cc22a595e10cb4,0x24196598658e2d829e,0xf0408194738494e0e7,0xa18fc74a40b708e825,0xb8ba297c7aa2e25f3,0xf0b8ba497c2e2e8e5f,0xc2f810b897c2e2e965,0x70cf8eb1b51c5f0b8a,0x930e3e81067c992326,0xcf8eb0a70419f246f,0x33e6476867d18ee255,0x40833e41c33e1213b4,0x67c29077c2837ccf8,0x50418e70419f0e4981,0x833e38c9020cf92321,0x49f0e3e8854717c4]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 52 829 [0x1060d040682129ac79,0x7c71e94c43410f121a,0x134407ac4b1c78431c,0xac073c4d40989a413f,0x452c19f852b0296014,0x52b05fbd458f18ef4,0xa58]) (by decide+kernel)
def stopd6_55:=stops 40 [0xe3cc11eb96e39d34be,0x7163f1c5ac2f81088b,0xfa3d91c5f3a7995966,0x71f45ee38beb015238,0xf8a2dc73a897c15288,0xdd4c55cbb32f1c5f0c,0xed53455cbb7551572e,0x462fa906b075861572,0x1f4483583cec322f6c,0x60beb038884fa25607,0xd80c52f8236c17613b,0x45ea48c5f520c17275,0xc739588fe55e3fa46,0x204e97c9110e3ea902,0x48b2f69382be90e2f9,0xea12628bd201265ed2,0x830499]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 62 1325 [0x631f615fbf75978579,0x34b0965d46e310945f,0x9af3b5e86c537a5af5,0x9b4db78db4f2362979,0x5b18f8f8d26e3c7278,0xdc93c0da0db3c2d78,0xb6efb683749cc6693c,0x139cef367]) (by decide+kernel)
def stopd6_56:=stops 40 [0x7a12638bc0412638fc,0xd145e849ba2f424dc1,0xcc90a697229a38bc14,0x31f419628b70a70cb2,0x4c75aa6a62ec39c27d,0xce48bb0e71c5f073fc,0xb09f1572e839dc15e1,0xc92dc99e6177f055cb,0x879b2985ec6985f021,0x76617c4874c3e89069,0x4fe43b827c09f3b82,0xf609f145f1009f2f82,0xbe0413e88fa041827c,0xfd02fad04f97c13ee0,0x842427cbe09f745f04,0x90ee3dbc85f6e09f2f,0x7571f827cc87706f9]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 101 1248 [0xed73852f0c7b73edce,0xeafac7358f6d27c931,0xc6b1ad8c6b5188cf5c,0x5b625b14d62dac6358,0x625b1b14d76c5372cc,0xf4d961e38a5c222980,0x4b14c0477310d2d3f6,0x487f452f05e71dcc3b,0x9884ebfb632bb57d5f,0x9c7c7afad0afcd8e22,0x8bffdffd7c6972f1e7,0x252123e38972f1c4]) (by decide+kernel)
def stopd6_57:=stops 40 [0xdf0e7f828af21f0af,0xa057daf857fc1c5f02,0x27c0af3aee04f875fc,0x8c5f133822dfe3a2bc,0x3e93221c7d26645ea6,0x4c5f04ea62f930e1ed,0xc94c517698314be1e5,0xa4bd283145dc22832e,0x1fd23c7f7591f4ea44,0x4b94513e19244b775b,0x13f083649f0d91a12f,0x436e5e942ce2f43645,0x2f6114397a36e28bd8,0x5f3af8feeba3d9438a,0xd49ec35228be20352,0x29e317c083]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 81 867 [0x914cc471c6bc453219,0xa64185310ef1c71aed,0x9f79ab18a6612123c8,0xc8aed92662c7cd5317,0xb9029a0cb364534025,0x2326aacd53648a3e44,0x33e31c453609c38a6a,0x4d40a6e23e3c318a6e,0x3871]) (by decide+kernel)
def stopd6_58:=stops 40 [0x2146bbb08fe14ec8bd,0x28b9c9f255144f8538,0xcc29c10e3d810d496c,0x44f827632dc29c1223,0x112b93e18e34be2e91,0x7c4f61725d92b8a27e,0x1725e85cb22f42e631,0x60b93cd24c316e242,0x462fa14627a1462f89,0x97a18e463d85462785,0xc2645e8688a2f61068,0xa2ec31c647a8a645e,0xaf1410e5dc20872ef9,0xe4043cbd14e08f14e0,0x10f376110386b8ef8f,0x3be2fc21df27e110]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 112 1334 [0x9b98e31ad3f709aef9,0x439cdc06b82d6cf70,0x235fa215846b8c7257,0x86d1adb235d72ee0b6,0x2d0ac36709ac5d7bfb,0x2fa5d78ee0362de8b8,0x29701a90f705a35979,0x37ed28f1c6b2e5dc6d,0x6b78d6f5acdf34866b,0xd0f4b82d6e9b551dbb,0x6956444334b2fbfb80,0x8571c6b6e1a4d49db9,0x94e639615c7c]) (by decide+kernel)
def stopd6_59:=stops 40 [0xa317cca31781a318bc,0x62e821e317dca3175c,0x19d9cbe8ceca5f043c,0x322e79322f633b497d,0xad087645c843b22f79,0x810396fc821cbb70c8,0xe86121387a8908a2f4,0xac2041843d1510f145,0x3ce102146b820c21e7,0x2eb35c317596f08906,0x98ef8a27e10e27a106,0x145dbb58a2f8906147,0x7797697a92e28bb495,0x13e9d897675e75a5e9,0x2f49fceccbb76d145f,0x1438be499145e9598a,0x2428bb]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 84 905 [0xa52589ca129ca43d29,0x92c39627304a44e605,0x4e702738c9694e521f,0x1294ac3ca9ca43c3c,0x4061c80a0e3c16589d,0xca00e4c470e48470e4,0xb88e1cb097cbc39501,0x5f63873203980e8e1c,0x74633c39c01cd82dbe,0xa8403a502a100e900,0x9d403a702a18cf150c,0x1d502feb0ea00]) (by decide+kernel)
def stopd6_60:=stops 40 [0x96289f14389e1488bb,0x9920c38f2241871ec3,0x31ce4833839c906447,0x419232419c1c611a08,0xc71920c6fe799208d0,0xe59a4d8244799208d0,0xf74f6241aa38f204a9,0x9f44870f69f4087b4,0x1f409dbc71ec88711,0x413a5f221c80fa2439,0x2e8275117c48274ba2,0x3a08f609d705704ea2,0x954471747be38baac1,0x38ae5551c5d2a98e2e,0x11a38be248871f4aae,0x208d1c7d5624087264,0xf41090e3e896a1c7d1,0x20a38be2438d1]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 114 939 [0xd88c979e94ac6d21f9,0xcf43b2090f4a452c01,0xb11541d98f16915101,0x4876403d318f8ff783,0x18f934c5441984f7d5,0x2915141470a8a03b61,0x3f443b702a30889d61,0x38c233dac5354ebe97,0x4ec09487d7d081e12f,0x27680f0f4878789d80,0x67befdd522a38f4a1e,0x1520472c3bf1ecbaa4,0x80f080782054401e00,0x16279]) (by decide+kernel)
def stopd6_61:=stops 40 [0x32d10e3cab02443932,0x23d10e3e841510e3e8,0xf64438d1f41110e3e8,0x71781a238bc0422238,0x3b821c7175c87174c8,0x71e80873b89ec11c0e,0x71ec0887471ec0844c,0x10e3d8264716c08264,0x559405f1988e2f830c,0xe2f8dd4715c6ea38be,0x8156cbe7751c5b3b98,0xc5b3bc8e2e9ddc7174,0xf697c93a38be77b1,0x7caba80be09d1ed2f9,0x4425f1c08e2f9df471,0x2afa02f8274884be40,0xc5f041c80ee77f1c5f,0x3831]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 86 1353 [0xe3acdb0cdf7ed29cc7,0x4a5c06a43d290b0ad8,0xd429f4ffbf7549755b,0x6956c2342b1ac2129e,0x7d0faa1a94d50d2d83,0xa92b8be910787d50df,0x2d089f7eebee798bc,0x521e9487605a94974b,0xfda9a87a5806a52c03,5]) (by decide+kernel)
def stopd6_62:=stops 40 [0xe09d7832f9e04274be,0xe5d0e7852f8274e0cb,0x10d39ec34e88ba2434,0x4b704a7a5bbc38fb58,0x84ba0990fd2dc53c26,0xbb2420a5dbc48f6495,0xe49917a4a317c11a88,0x9322e49462e8235c15,0x3ceb1220799249f2ec,0xc1d648235c1d758938,0x264f3240844cf10849,0x64811e648264b32408,0x7924a12ec919897618,0x511e665a88ba105705,0xd689917a8a317c0844,0x760910749f420ae111,0x11462e928d11]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 101 970 [0x474a4dcdea92c39487,0xc4fa22a500c5291528,0x4fd0dd5e6392ea8bc8,0x7cd64baa7292878cf4,0x41b15347a2a60152c4,0x897d894f63f589fa22,0x9e454e02a60f0a9033,0x3d405c4b15340a9833,0xa784a7dfb14043106c,0x28180f541628102e22,0x10f58179e71fac5010,0xb1408253]) (by decide+kernel)
def stopd6_63:=stops 40 [0x4478847088eb44c8b9,0x445982099447982113,0x6288bb0c30488f3099,0x7b0226b2dc112d96c6,0xe596f581323d6b028c,0x70471e5b900992dc10,0x1dc18609c1ce132e0b,0xcf2f8bed017c13ae10,0x3423839c2384077203,0xc4119996611c3a39c3,0x4226ac678823331133,0xb84cbc596e088a4b70,0x5b84c9c796ef1a1325,0x5b2fab06b96e452132,0xe1096cbeb44d657da2,0x525eda78f2f8213595,0x40c62f8205e44beb49,0x81645e8]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 109 1283 [0x453f6a52963521e1f9,0xb7de15247b8c427b57,0x2ae4a5a10d254df695,0xc71540474a5b188a9e,0xa961276c638aa21286,0xf445511e499a2a8008,0x22a684f5a14f9a2a60,0x732a54468a10141695,0x53afa5ceb18f54ebe9,0x2b635f4ae8f1c6463d,0x90f248df4622a708e9,0x216a42d37cdf48da2a,0xa3cd485b147da8fb59,0x475a5970]) (by decide+kernel)
def stopd6_64:=stops 40 [0xa2dd2ac7f08102e8e7,0x66a70b71e5385f0e5b,0x5c13b2f8209d8589dc,0xf06689d97c27616e5f,0xd6104ecd1dc27622a5,0x5e90188a96e10ed4d1,0x9513d2f8e147d0870a,0x5e3f87cc62f92b47f0,0x5b847932f822589769,0xc62f84f6817c19a1ae,0x77082cbb084165d8b7,0x6ec8bd1378c5f1058f,0xae041393e7909b9762,0xdb9a39ee322f6e462f,0xb0b72ec21029a39c21,0xaf3e44f42dc2bcfa20,0xdf02dc2bceb1690b70,0x2305797]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 45 999 [0x6c958aebbbbd737cdf,0xe77febb6638aa8d226,0x154c4751cd57aacbff,0xe8aa81d7455302aa0a,0xb0e2aa815543a]) (by decide+kernel)
def stopd6_65:=stops 40 [0xf2ef9057976c82bcbd,0x9f8104e44f4fc2070a,0xb827c13d3b820b489e,0x45f1013d2f8209ee43,0x4e4bd09f04e4ed13d7,0x27c1693b44e5d17a40,0x8fc0b7645e85bc62f8,0x8c7d046518fc081a31,0xc463b82043c63e8272,0xcd2118f6082a31bc11,0xe42463477048c80ee0,0x742068b83b42720d13,0x866868903d420688a3,0xe4272647c840d13476,0x1ba11c323b42043b23,0x68ed0cd20c8f508299,0x390a36c27270758464,0x1c0439d619bc881e61,0x1050439b61]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 87 1010 [0xc721f0f9792e392d3f,0x493438776ed5f57f2e,0xc1446bfff8e22ab04e,0x55431579a8a7e59155,0x2ab077aa8e2ab88e31,0xbca7d3f9af5c5320,0x587878ab00559058ab,0x33d75c855a19225af2,0xf5b0ab8055b196156c,0xbcd53d62ae8cc62]) (by decide+kernel)
def stopd6_66:=stops 33 [0x21cd1d619a4021cf3,0xcd20e0e70829c19e1,0x6e1060cb70cd2028d7,0x3063b901832dc81dc9,0x45f0c1ba2dc22b297c,0x9add15e966e8bd5657,0x89b4794be2970c52f8,0xdca6c794be1093372f,0x297db8cdcbe29b3352,0x4d1f47c218a5f13686,0x5f0ad8629a3e85b431,0xa5f0b68629742da18a,0x2a5f0ad8629742b618,0x2b65d862bcb97c18af,0x846ee3ac237715e2da,0xb6]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 56 1374 [0xabf7f3acbf7f585b59,0xacab4ad6b0eacb7dfd,0xd55dabd373ff3fc2b1,0x972f1c48a38d576aac,0x4ba6cb4e467a9c9638,0x55d269e525972dd369,0xd6ee2]) (by decide+kernel)
def stop_d_6:=((((((stopd6_0 ++ stopd6_1) ++ (stopd6_2 ++ stopd6_3)) ++ ((stopd6_4 ++ stopd6_5) ++ (stopd6_6 ++ stopd6_7))) ++ (((stopd6_8 ++ stopd6_9) ++ (stopd6_10 ++ stopd6_11)) ++ ((stopd6_12 ++ stopd6_13) ++ (stopd6_14 ++ stopd6_15)))) ++ ((((stopd6_16 ++ stopd6_17) ++ (stopd6_18 ++ stopd6_19)) ++ ((stopd6_20 ++ stopd6_21) ++ (stopd6_22 ++ stopd6_23))) ++ (((stopd6_24 ++ stopd6_25) ++ (stopd6_26 ++ stopd6_27)) ++ ((stopd6_28 ++ stopd6_29) ++ (stopd6_30 ++ (stopd6_31 ++ stopd6_32)))))) ++ (((((stopd6_33 ++ stopd6_34) ++ (stopd6_35 ++ stopd6_36)) ++ ((stopd6_37 ++ stopd6_38) ++ (stopd6_39 ++ stopd6_40))) ++ (((stopd6_41 ++ stopd6_42) ++ (stopd6_43 ++ stopd6_44)) ++ ((stopd6_45 ++ stopd6_46) ++ (stopd6_47 ++ (stopd6_48 ++ stopd6_49))))) ++ ((((stopd6_50 ++ stopd6_51) ++ (stopd6_52 ++ stopd6_53)) ++ ((stopd6_54 ++ stopd6_55) ++ (stopd6_56 ++ stopd6_57))) ++ (((stopd6_58 ++ stopd6_59) ++ (stopd6_60 ++ stopd6_61)) ++ ((stopd6_62 ++ stopd6_63) ++ (stopd6_64 ++ (stopd6_65 ++ stopd6_66)))))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 stopl6_1) (LevelN_append stopl6_2 stopl6_3)) (LevelN_append (LevelN_append stopl6_4 stopl6_5) (LevelN_append stopl6_6 stopl6_7))) (LevelN_append (LevelN_append (LevelN_append stopl6_8 stopl6_9) (LevelN_append stopl6_10 stopl6_11)) (LevelN_append (LevelN_append stopl6_12 stopl6_13) (LevelN_append stopl6_14 stopl6_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_16 stopl6_17) (LevelN_append stopl6_18 stopl6_19)) (LevelN_append (LevelN_append stopl6_20 stopl6_21) (LevelN_append stopl6_22 stopl6_23))) (LevelN_append (LevelN_append (LevelN_append stopl6_24 stopl6_25) (LevelN_append stopl6_26 stopl6_27)) (LevelN_append (LevelN_append stopl6_28 stopl6_29) (LevelN_append stopl6_30 (LevelN_append stopl6_31 stopl6_32)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_33 stopl6_34) (LevelN_append stopl6_35 stopl6_36)) (LevelN_append (LevelN_append stopl6_37 stopl6_38) (LevelN_append stopl6_39 stopl6_40))) (LevelN_append (LevelN_append (LevelN_append stopl6_41 stopl6_42) (LevelN_append stopl6_43 stopl6_44)) (LevelN_append (LevelN_append stopl6_45 stopl6_46) (LevelN_append stopl6_47 (LevelN_append stopl6_48 stopl6_49))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_50 stopl6_51) (LevelN_append stopl6_52 stopl6_53)) (LevelN_append (LevelN_append stopl6_54 stopl6_55) (LevelN_append stopl6_56 stopl6_57))) (LevelN_append (LevelN_append (LevelN_append stopl6_58 stopl6_59) (LevelN_append stopl6_60 stopl6_61)) (LevelN_append (LevelN_append stopl6_62 stopl6_63) (LevelN_append stopl6_64 (LevelN_append stopl6_65 stopl6_66)))))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:2673=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 188 188 2673 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=2673) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0xac006acfe0c006acee,0x8006acee0035670fe,0x76768000fcec58be,0x2f4017dd80483f3b28,0xee006ae5f08f802f9,0x2c3f8176007f06ec0,0xc57a00be09d801ddd8,0x2c5f117802f8e44017,0x33cee180033cfc0cf,0x9eb0fe040033cfe0c0,0x7e00ba080033cee001,0x5f118802f8b0401745,0xae9d846600be35b00,0xae9fc1800ae9dca00,0xae9dc00574e1fd580,0x2c32f034c0178100,0x597c22e00be0058a5f,0x51ec2f8008]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 870 188 [0x52084be948212fa71d,0xcfb9f423a11a63ac4c,0xbf9662266c931042ce,0x331070ec71d2adcefb,0xd2698eb31133113311,0x8c2c94772592917fd7,0x64b2458fe445cb197f,0x5d9608ecd5c759c2c9,0x9cf84d9764aec8c731,0x19af765d97959c8475,0xc9117f942cd5b2d559,0xa42105292fc75b2d92,0x4222d9c2cb9211d9f3,0xd652cacb4758c222d8,0x908535acd66a8eba94,0x3a59738b292b5fd7f2,0x1dd7f5fce109210a5e,0x128b36d0b3e7738b2f,0x82109535910c7146f2,0x28eb25aca410d5d5c8,0x9255b30db1649d9ae1,0x38032574e484294e4,0x6909212ede5b244926,0xbd48d3611d3ed948fb,0xaf91070e49bad136ca,0x9aacb3e7facab916bf,0x4ee948cacd5dd35ecd,0xcb2e2a724e767ce908,0xf3a4b212826bc8aa6b,0xbca112cdaebf39c839,0xf5e90852f2b2309826,0x22b648ab9164a13beb,0x1356108b9728ee5b25,0xbcb4a9baebcb2592c9,0x8c5584d794b3e7772e,0xb9dd2450ac75b2d920,0x90aab2dacbeb738212,0xecd7094759157291d6,0x8eba76485e90a4b5e4,0x1d17e5988b5faf21ad,0xf222a9b9222ad870e9,0x645b2228de72267f67,0x51594aab2955650883,0xfb56cdcf9f1d66cad6,0xaacefcf8ed5b2d9fb9,0xed5b2defdf7ed5b2f0,0x4e467b9cf9d2570cf8,0xe1cf9d2d909f1d6ae5,0xb195a61146d7f3b67c,0x58f1ff1ff2119210a6,0xc27c26cb6582164a4d,0xcfb9f623b5619f1d2a,0xbe95aaecacb1f5651d,0x474eb66ada6bf7d086,0xf3ee7dac6c4413d2b4,0xcb364992bc842c537c,0x7dceeafdfbcf2cc441,0x8b658c9b651d4adab7,0x3b6be56c95b6b0e1d8,0xafac4cd52678ecd79f,0x352cbcacbbf1dc97c2,0xb6667cf8ed4b24ecbb,0x4f691dab65bdfbefda,0x9477de7ce9ad5732d0,0x5acec76b3eca9cd57d,0x73e74e7cd6738cacf,0x9ac6528e26e72d673d,0xbb77948429394afabf,0xc7555eabd66b59791,0xbd7cf3091e4aeacf65,0x8f3ef3efde4a1]) (by decide+kernel)
def stopd7_1:=stops 40 [0x4c7d0801b0fad858be,0x40361fc1806c3b806c,0xe8200d87700d8b0fe0,0x5f260802f92092803,0x49401dc00d74be1f70,0xa0161fc0849401fc18,0x26197c1049401dc24,0x4fa00f325f003992f8,0x4ee0098374fa100037,0xfe0400374fe0c0037,0xbe0800374ee001bab,0xfc802f8d7c017c58e0,0xe826cb17c1461365f0,0xf830009b3b920009b3,0xb8004dac3f810009b3,0x146800a33f820009b3,0x19fc0085cbe28d005f,0x265f0b9802f85cc005,7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 858 310 [0x3b5d6b2c79abaafc79,0xefd61232e5eb19f6c2,0xa26eaec798ebc71e6a,0xb191943732dbb7653d,0x97de6ab35ec2554dce,0x4630df358f359acfbc,0x535d6322dd567ceec6,0x266cb4a9b08ed66b35,0x37efd8425f65cca1ad,0x18cf631d36dd216e92,0x5596a6b2fbc8caaaeb,0xa6b3efab5bf79ae44,0xbac986f247db4ade69,0xb2471ba4e68eb25afa,0x611d46de7cfd64de6a,0xa5ad870e5a5ed9698b,0xe7aa17f17faa431b9a,0x38d8c751368dbaa54d,0x83611d28d96328dd63,0x958e09191666bbaea8,0xb58f258fcd7337f577,0xe96734973cf9d293e3,0x214c71a5632337f9d8,0x490852f1d2c9646124,0xe7ce5978eebfafe708,0x10973f7ec831e65f8e,0xf259e6b9482b22aca4,0x124ab24ac294e4934e,0x3e571f571e763b92c9,0x2b2cf9eab2c96be41c,0x3e74fbf691defd9166,0xd57d5f771e734ac767,0x71a13337eeddb39c11,0xaee317fcf318ea38d4,0xcde3a90b521694cc23,0x3399d6b3e7cf3cf9f3,0x98476aeac65771fb96,0xbac797792e798e3cc7,0x74638a45771c75f72b,0xc650e799c763ce7984,0x9d47738f32c6109732,0xcf35c8b32c695e71c7,0xdeba7792f614a5dc69,0xef354eddc71a46b23a,0x396317f8c387aace3b,0x8daba8ee72c62fe58f,0xf9d25f8e91652b5ae3,0x2fc74b3eca9c91c37c,0x2d7f3967ce1cf9d259,0xa4256463a15942cbc,0x79e6592cd505712921,0x25f79a957cf328e84f,0xd74ae30ff08ee4b3ef,0x7f87fd4aeb2229728e,0x501bcd657431c592c8,0x59aa7658c3feb1c575,0xfda5259a476b55eab3,0xd9136c8ab7efd843e,0x1d6329aba90cf631d2,0x1bc924292c97bcd72d,0x451b24e48eb25aeb24,0xaf9648e361c3a47724,0x5d489b631d30de7ce5,0x666bacaeb252eaca5d,0xec24641c4dfbf69491,0x3e7ca48cb1e54d4742,0x45f53e9f4c79cf25cf,0xd535494e5da52defa4,0xe5fa75f182ffbf4c3f,0xb20e429497bf7e9497,0x2cf9c39f352fcf3799,0x7aace59f3b676469b9,0x722e74a34d55daef3e,0x36dce7469b9c39f396,0x3d07f2a42236d0e72a,0xd0de7ce0ff54d3b761,0xb9c27b52e81b]) (by decide+kernel)
def stopd7_2:=stops 40 [0x800ba97c0028c5d4fe,0x80051963f802a0a33f,0x92000a33f94000a33b,0x81000a33d80051a63f,0x82000a33b800519c3d,0x5f0b08600730b0962f,0x8401dc01e6cbe17700,0x11a802f09d40178105,0x17c60200be395005f,0x297d17c0157a3f8514,0xd1dde8b17c03d163f8,0x7a907f0c01e8fe5003,0xa0803d1dc0807a3d80,0x802f801649743f600b,0xc006fcee1d1005f1b3,0x8006fcee0c006fce60,0xe7f2a2c5f005458fe0,0x6080547e005472]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 887 411 [0x982441c9539e410967,0xf973c8218e376ee988,0xbf4ffcd7cfcf4a4227,0x29fe9ff5d3fd294fff,0xc79f492b8ac387485,0x2e79b52148429429a9,0xf42115c109ce4af397,0xd38e9d7ec57e8c75bd,0x5dbb4e74ef3e97a453,0x492ef292c8525950de,0x91524dbf7d087a379e,0x9256df36d39f3a4354,0x424590a721089a8bca,0xf79f384cddf77c2149,0x260e1d076e5066bd75,0x390ebe58e23655ba62,0xe722de728debe50f9c,0xe1c9737d9bbaf2b20d,0x594a4886b3aebe8420,0x9648b1fc2114ba4772,0x35eb85266ccf9f1d2c,0x48eb56109ab28550e4,0xfafe6a12ac8206b1d7,0xfce10aa178e964a16b,0x1143967cf509c2d7f5,0xd7c20768ecd6529ac2,0x25f859f395655c8b5f,0xabb56a964920627c77,0xae84f7d19d77259281,0x76ad96a8725039fbce,0x9e7cfed246eddd7dd4,0x7ce0ff9f210c790e4b,0x9f3d15d9f3b284dc96,0x4d284b9ca1cf9c2177,0xa1b41ff395436e73a8,0x210927f29fc9242108,0xe9dd28cdc9313572af,0x108a3b75fd7f27025c,0x3f85496a92daea3b42,0x2ed5dd690348b64908,0xcbf2fea45f3efde792,0xbf2845fd565f917e58,0x352c94b245f97f92fc,0xd907c84294f848b904,0xd3e5f252baf3a7ad2c,0x9738d917220f94e6a5,0xdced652ea034b9632,0x522fa993725f25cba6,0xb7166ca399cea9159d,0x965ce222aca4e754be,0x3cf242f6260e59d92c,0xb164b210b658eb24ae,0x84285b46dfa1097d17,0x64b259f3b1cd639a1c,0x9aea3362bcaca36109,0x75b9a1d4a6e421525b,0x76e94b6c1c3ad6c838,0x7c38707fc870e58c3a,0xd6c3874ade70e1f5fd,0xd91106ea1c838738d9,0x72ac387cfd6441b2e,0x734842c966e7cf8e91,0x9a96667cf8ed4b259a,0x63a52e58ea592f69f6,0xf3d4b3e70e7ce54967,0x8b5b168429d8e942d7,0x2c9646163fe3fe6a4d,0x6acb1cd691da965292,0x254848cab24aca9281,0xd711d0a429ca5e3a30,0x8e8433232ace104614,0x5658eab48ee539484f,0x9f396be52c9497d694,0xc8b5faa46107091a57,0x9104701a446f237c75,0xe6f2e5f31d78f2592c,0x2cf9d576e5566e488d,0x6579772c4598f2aff9,0xecd5dcbb34c4aff759,0x4d2c94893630b255dc,0x12d]) (by decide+kernel)
def stopd7_3:=stops 40 [0x8fc00ab11fc18200bc,0x547f00c45e00558,0x17580017d8002a3eb,0x50509f40151cc9fd80,0x2a2173f8005097401,0x2a39b3f88dc02a3f8,0x7000f12f802a0f13f8,0x8fe0a5545f00541ee7,0x547700541d67f4000a,0xaa41fc3002a3f9400,0xf802a947f0800a8fe0,0xa8ee00a931fc9002a3,0x802a3f8100547f0600,0xe005470fe00a961fd5,0xc017400644bc1d5005,0x52860077001952e864,0x5280387f05282007f0,0x147005f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 794 509 [0x222a4108089f1dcf42,0x42561aac35c1090704,0x42a1d6ff2262084c0,0x5a9a10b8292d4d0858,0x868043202180ea579,0x787a10e87421c010d8,0x842d6d08807a10f808,0x561110257f57f2208,0xf196b6abfad6d088c1,0x64557f225ed97b574b,0x25011df5d08903aea5,0x81ed582270c1130742,0x3aacafeafe1148f422,0x7095e4df1c6ee30864,0x84301c105070412020,0x8cf308a8163086837f,0x38c22d0c5b422c0115,0xbc4615845c2337e6fe,0xb4dfb16d08c0316d08,0x9c6ec24613377e3ac5,0x311576337f9e672309,0xdfc71e79de6e376ec2,0x6d08c83a71d1a57194,0xc784704681c1198ab1,0x42350c5b638dd950da,0xbfcc23719846c2ac5b,0x8e4104702aac5b4df9,0x37610d875d08e81bf0,0x8ee63c9bf37f19be,0x7bf611d808743a10e,0xd632308f84611e808f,0xc9f23561b1847e0ae8,0xf7dff5a09005c742b,0x180d69586ab0df6121,0xc24611848a02440412,0x808ec04543d082c656,0xf3087838b849012123,0x12500924174842471e,0x461268093010496124,0xfbcc21f0e2ee5b0938,0x10602094004b849e3d,0xff849e1211e008ac7a,0xdbb09e83f842909480,0x2410a52c54b3adaa69,0x50152129848417b16d,0x404260a38cd4b82d09,0x2ae33425601280095,0x22004107020834041,0x68378458230884042a,0x490023e11847a0de11,0x8042379bea43fe5cb8,0xbcbf2fcb1845c23088,0x3082580412b822379,0x73ebfaf91173d48259,0xc25a0b9369cc4ce731,0x104ba1825c0c412d88,0x213030b25eb3620978,0x3822f14cc10b0a9158,0x82b385eb9ded5d08c8,0x18412f8267f2096c14,0x60010202629b411986,0x826104412f8267f8c2,0xa761120a37d046818,0x82099017098c042131,0x4fb4904ce026604132,0x94504d00df4efd3737,0x91904d22337d3b08,0x3bfe4df4ec2261411c,0xe182230410802083c3,0x3f19846a3308c05044,0x940142125048480282,0x12902842490967da90,0xb041584b20a104a612,0x4134009981104d4025,0x6e13fe136009ac6be4,0xd87a108809c004de02,0x82639a9090429eff08,0x704de0b5f8c2710121,0x4e6027205fde61140,0x3b0209d4104e814d69,0x9bc242011b8f421201,0x48704ee0824b049220,0x427005c2541efde611,0xf6ac13c0b9f3e3ab33,0xe3b5609e8304f233e7,0x9f384f82a413d879f3,0xf83cf9f1da904fa09d,0xa0017bcf9c27f15209,0x42a4140899f3e3b520,0xa3b520a0c1679f3850,0x8412c8222fc88bf2fc,0x4fc2b184f62a413c05,0x15ff0a101105022b18,0x14400a1c1050c08824,0xfc241220a281242890,0x4f83d64d8516089d,0x414200a0804fe230a3,0x48428e0148510028d0,0x82fc2900147822fcbf,0x214880a24666e6e13c,0x4948a9291e7e785240,0xf9c2108294d7e3ac5b,0x233e748420a282521c,0x20a4c052]) (by decide+kernel)
def stopd7_4:=stops 40 [0x3b8026396c28e00b6,0x63f829420033829420,0x2f8a3c0163f8bfc01,0x2c7f264802c7f1478,0x30058ee10d005f0868,0xe8000b1fc11258be0e,0x7f280058ee001d658f,0x8b1fc200163f86002c,0x3002c77004c58fe012,0xee0070b1fc080163f8,0x224ee0073e5f040058,0x224fe0400224fe0c00,0x270fe00112b0feac00,0x224ce0800224ee0011,0x59c017c005e4be0800,0x7061070077002912f9,0x4b47ebc3f04107007,0x106001f4606003f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 762 466 [0xe9a905283e7c773323,0x7e06a414a820a4467c,0x3e423b520a5874f8e9,0x15209e8442cf9ca59f,0xa0c5630a000c8c27d,0x219f3851c029701420,0x8107220a5410526029,0x1d277f77f277f220a5,0x29a014c80a6044f9f,0x4e0cf9c89dfca10536,0xa784614e837db5fe41,0x38d0a80567ce14f820,0x1f11d57dd848c89d69,0xc61508cf3391d738eb,0x54602a2052e1d39f3,0xeb007541054833e709,0xb42a70415308c2a500,0xa94fa53e5cba6a364d,0x93415404bb49e94be4,0x92962a75f0890aa426,0x5633e74a42aa094848,0x29c0459d996b32d485,0xa90070f9e3ce15008c,0x51b26da6fb51368c20,0xce441199683ae13b7,0xe70ab4054c02ac014f,0xc21172e51dce12c022,0x19c82af19c82ae0459,0xa6b5216267398882b0,0x5988c2b2089342b104,0xa820fe8439c2b40c41,0x53c061040402b60415,0xe77b5759829f1522b0,0x40401d8091dc7fa97a,0x15c020adc105660210,0x6f36bfc9576e7ce44,0x3ce82b80415b88c2b9,0x34d0e15d0087385523,0x7c02bd0415e020aec1,0xe094a6a73cfdfb4905,0x349586bb8e30b00057,0x6226575a1018265a4f,0x215302842a309acf3a,0x41215382842a209d7d,0xdb261a6eb510691055,0x3045cb9172e54f5b4,0x4416080acc055c0882,0x6180b0811058002bd0,0x16380b18058a02c401,0x92559b9f3852002c80,0x8e082c211859201d91,0x281172e1f3e70a3405,0x4d535a16400abc170b,0xeb385422988999a6b3,0xeb51068c20aac070f9,0xa683b413374db261a6,0x9602b701580ce44119,0x4b9fd1d22dff0b0805,0x38059a0a9185f7e10a,0x825209482cf111d20b,0x38e855c0a12bcd2494,0x20b4c05a402d101680,0x16a80b50124290a421,0xf3c2d60169020b4046,0x6c00b5c16bf384ea33,0x2da09085b208272041,0x42dc0416d8220fdf84,0x2d301578cfcf0b340,0xc61059c038768e85ba,0x1580ce30b394b5f2d7,0x7016b00b7805a0163a,0xa127f420b7405b402d,0xb8005be1df8e85603,0xdf3e74ec742e201708,0x7582e40e2a42e30cb0,0x172897cbf3e718e2fc,0xcc163924611cf1d28c,0xb8c7be84233d88eb05,0xde85ce3d094d1cce60,0x305d0182e401c3c475,0x5a6ad05cc33e760ba4,0x606505d4327c2afacd,0x661768a905d81e505d,0xf9f1da905de0b30bb8,0xbc85482f115a0bc06c,0xcc5082f405985e6330,0x5626aa6608e85d42a4,0x5efb417b02d05ea0b4,0xbe4305f0339482f704,0x5f41d95d0bac55d60,0x2fb05a6628e0bd43c7,0xaa0bf451730bf0168,0x6000aec2ff159e617f,0xa0c040]) (by decide+kernel)
def stopd7_5:=stops 40 [0xae1bb005f243000fa,0x8008c97c19200be5c0,0xfe046001fc18c003b,0x13f3b821800771800b,0x1802f820013f3b8300,0x7c15600be13100570b,0x78fa8000f1f8f001,0xc1801e3b92003c7d08,0xc77003cb0fe0400f1f,0x30005f003032f82003,0xa00ae002025d30005d,0xe002932f95a4017c15,0x1ec1a0003ba000887,0x400077400070f60500,0x2b5802b83bc3003982,0x1dc015b4be189005f,0x18297c103bc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 997 752 [0x81058e0bd81c77231d,0x2c786060266cd5761,0x2599b55deec76b4182,0x19a4b9e7ce90841828,0xb0b282f715f9f08306,0x48307010830507282f,0x14363b98612330c205,0xc24214d50604065306,0xe641860284183820c2,0x2421484aceb0830d19,0x1167ce70830e059c21,0xcf9f3cc830f05a0bf0,0x10188088ee6a4958c2,0x5fa0a6f5705f008831,0x1890220c1426a8b98,0xf041860290435cc313,0xe618b00c541ff94830,0x2485fc29d862e0b295,0x18ffd218400a5218c0,0x60c6411269db1062c,0x25630921848ca5618d,0x418082d05f21e3b9a9,0x3870c18506062831b1,0x18e8220c1c0638088,0xf07fe59f3861a0831e,0x531682129e9c759831,0x9fa1900f42504698eb,0x73e76a6a6a0e1d8e3b,0x292d0476476bed3447,0x20431d9f3a42106421,0x41cf9f083230e2a432,0xa0c940ca0c900420c8,0x502e1383270e0c9814,0x74e70ca8106520a506,0xcb067290656339073e,0x5e223a19700cb43c20,0x21210a425066006506,0xaa0cc02ca0c901066,0xcd410668033304199,0x3aa4197838e08419b0,0x6700bedce486e19b87,0x3251431c11d6bff70,0xccc71c19d074718650,0x14e706782a833b1431,0x576833f019f02b833d,0x58e8e3ab8330011d,0x84163b5a0d04165e1a,0x212b832109220d0c06,0x866408329041910738,0x8ae0cec17db8aae78e,0xc13834601a280d1016,0x32a019304a42920d1,0x7829c19c00d2010666,0x24349041a3060d1006,0xd0670c9c2434a154e7,0xa58220c8c070e91d0c,0x220c90069a08834c01,0x74336019a8220cac67,0x7e034f01a70a95ffac,0x344141a00a0d40506,0x3bbba4731cd7b306a2,0x8ad0db2ab826bf3e77,0x3b28eb06a61c1a902b,0xd8b4318337111d0d50,0x306aa186674eeb470d,0x661ab82e79f386ac02,0x403590568b9a560d60,0xbb9e690d6c3aedd86b,0xafd7c26dd269aeeeee,0x1ab986b82a3066e2ad,0x761af8761af0ab06ba,0x19a730d8426ac1b006,0x4cf9f1dab06c618362,0x183650ce4b93560d90,0x39c9aba568b5a11823,0x6258dafd7c16c89969,0x53821bbffd460d9804,0xddd9c1b48725dffe97,0x7558ae08c4e706d41d,0x61cd9f3d5c4e71739c,0x5698e0db01138a306d,0xc1b70ab8e3b86da19c,0x4706b8023999638a4,0x700e0dbc39cc573ffb,0x6c0023aa4ce6739983,0xce6084549583640570,0x437105495d5f4ac31c,0x26a12fb15b4352090a,0x3fff5495521b080d5c,0xbc14f43381efb9f395,0xdf4a4724372010890d,0x22aef86c40639df739,0x61cef95cefbbe5706d,0x4d1535835304cef86e,0x6514cc1b180d6055aa,0xd83750560dd0158883,0xab070ed7fec1b70cf9,0xacc1b980dc82521b80,0x771e86ec3d66b9f3e3,0x353e7c76a10de0043,0xb520de87a908379049,0x78033d1941bd8f69e7,0xd20df01420de40cf43,0x58e86fa3df598a7af1,0x6fc021143a42cf9ea1,0xbc80e00040f5a0dfc0,0x70df01070403810441,0x725da509c746314b3e,0x10b33f6c867b2ebf3e,0x60e10043830]) (by decide+kernel)
def stopd7_6:=stops 40 [0x2f86b4015c43200be,0x3acf61eb005f2b78,0x35e00ae08003acee04,0x7e05f802f85fc017c,0x381cc180703b8600e,0xe0061e570401c0ee0c,0x3b000a595c12a00a,0x85000ee500221d8314,0xdc914003b940094770,0x77025000ee500131,0xe1dca002c3bab28,0x623f000b12f85947e5,0x4597598017598017c1,0x418c007e000bd2f800,0xfc906003f840c007f0,0x7f061800ee180131,0x3001c3fab0c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 1012 901 [0xe7cfed253b775f791d,0x49435604e3ad90e4b9,0x9d15827bb8c11d341a,0xe421ab65aa1c940e75,0xf3842ef3e7a38c59f3,0x3673b67ce509739439,0xe9dd1c6a84b2496b4a,0xd5616c9464adb2702e,0xef7dcf9dab29ec5694,0xacad559137b9094f6a,0x9f3b4d7966aecc5a68,0xafdf4ad960e56a9257,0x6a4cc90b3f3e133074,0x72967cef09c9725e56,0x9ce41cf9ca92ca4a2e,0x2c10b17e3a50b39ca5,0xab92524592ca4a4acb,0x62967cf3584f4b4c10,0x6cfbe904f6a998a1f6,0xb29ac823153de3ad96,0x9494af7d08594c4756,0xb569093d3f63a14853,0x94e52f292b22cb4f8e,0x391126f2455c899a3b,0xb30768ed577591106f,0x59f0b2109b61552515,0x74e30467f725c97959,0x5e78b499fc9cd697b5,0xaf6b34718a566236bf,0x3b56c97c2cfb9f7359,0xbdaba11886357afb3e,0xc5d79f6d2551a4ebb4,0x7359af6b355b1aeb88,0x729fffe133742cfb9f,0x7b9c91dcb8a3aecbb3,0x94c125e45b094d2f9,0xe3aecbb2ec968e39eb,0x8ef6867b537f4dc239,0x4c597936dce98ebbd0,0x51d545704a62ba6b29,0x1dab9a4bf2eb823b54,0xb421aaba6ba26db9c9,0x46fbee7dc97a5efb79,0x97dffff7d2afad5f5e,0xb5ed67d7545653d22d,0xc9a577bee5ceafad5f,0x6cbb6e733ecf939d9a,0x7315db59389ce67313,0xee488bed5c35d5d555,0x9bdf48bdf59bdf488b,0xc67b7c3421717da73a,0x39d922764bedd7e936,0x5b5ab4aef5638ace29,0x6e75e6dc6fdbedee89,0x3a358c77d6e7146ccb,0x92fc8c2d099a2155a2,0x14d5d58d96cfb9f6ad,0x49ec697af1d772ebc2,0xd08d96c94abfc9c769,0x777d7ebf3aff5dcebd,0x5dcfb91b5fafaff227,0x9f73ed5b2d977211df,0x4ec2504cddf8ed5b2d,0xde423673cd25658667,0xe5aeeeeebb9e7ebaed,0x2d5cf236bf5e9035d5,0xe7ed5b2d54ecd06d5b,0xcaab3bf3e3b56cb67e,0x89356cb7bf7dfb56cb,0xceca5251a9dbb09ee4,0x149ab95394a463b905,0x97ad9aac931046a933,0xecb25db8ead922ae7c,0x5b263d1b4fdbc842d4,0x6d5406e9d9a6e36aed,0x6095926af9f3b66cf5,0x4d970dd426e9d9c6e3,0x5ecd6638db236d3b6c,0x4ac49ba6628de756a9,0xed22eafdf421afac5f,0xad9aab6a4d84f4231e,0xfde675b50de7dcd7d5,0x8899ab933b6f2cfc46,0xb7efde681b56de5989,0x3295bd6ddfb7c76c9]) (by decide+kernel)
def stopd7_7:=stops 40 [0xf041860077041800ee,0xb6097005f04182007,0xc2003b8018996c12e0,0xe007465f0ce802b820,0x802b82ec017c43600b,0x200483f8044907e06d,0x7f060120ee009a41fc,0x4017c100483b801c90,0x830088770a9802b897,0xee011161fc080443f,0xa54be571005f04011,0xf04a800ee0d5001dc0,0x2f05547e683f00685,0x41000fa0010a5e0728,0xec20300398400987d2,0xd400be2800ae100801,0x7a4be]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 1012 971 [0x16b307ac183cd19626,0x29983dc01ec0ab54ad,0x1279583e301c3b07bc,0xab07ee196b6cc69346,0x98f7d0fbc07d81b3e7,0xf203f81109983f601f,0xfb01fd07941f282907,0xfe041fe8220ff01243,0xcc1ab840005707fe03,0x201060fe853840104,0xef4bf09220180a43ff,0x841fe04a56508082a,0x3e748421000139ccc1,0x6507cc367c210143b,0x67ce9a9080e1e5080c,0x74f8e97e06a4204027,0x807f4065173e421024,0x41c88408042028102,0x64a0f9c7cf84518409,0x9e4ecf9c4031520ff0,0xcbaf08535758e6bea4,0x8181840b0456ced09d,0x11cd51d10343b08eb0,0xc2070cf33955ce8b1e,0xea6a5220782f7dbf1a,0x44269dd08200e315dd,0xa4244108c209008910,0xa56105067cecc20984,0x175ef4b4bdaba56bed,0xa2a304773e75a9a12b,0x19f3d55bda10585082,0xc0cf9fdab082418417,0x6aba1f20208c9ec20,0x6415dca1082a2ac208,0x1610447bf6ef3e7610,0xf5e20d810585083402,0x417154c20e8107016b,0xc2058226107c083c08,0x1205f442005f6b3cca,0x2d22104c7be8425f44,0x804190318be84d7b5f,0x404221e88422be883,0x108c308302df9f388,0x2b081808984240211,0x68421050070ed4c207,0x441f19f395866bdaf8,0x5094dc759842419fdf,0x4260e4947042c10842,0xafca660842128a9f08,0x4290f1d708501c2138,0x12b8a4212849108540,0x48639ffc42b091d2fa,0xb8085a042c15a10645,0xc1084e1290b0424e10,0x10b053893771b6210b,0x21806cf9c3f2021706,0x98070ed1d22d885012,0x4adb671d08c54f2210,0x42c19ca4219010c45,0x9d67cf73378eb30866,0x388e84cde3a5284341,0x9d0be113d1da10d457,0xa44361548425f79e75,0x421c0a10dc50bf91d0,0x21aa68387a10d467cf,0x887233e75a5a50bc74,0x11d441b1aced28138e,0x21e08c43b0110e8042,0xc0a06376ee310f439c,0x7384410220010fc087,0xe41b76a1245ae71a2d,0x3186e20d8707d02b4f,0xfea11108140bb8ddd6,0x6cf9f1dad3f888629,0x604902222820d63111,0x75666940d5dab54844,0xa775a09efa33aea1ed,0xb08901aa1111c140bb,0x40835a112444f9f1da,0x1bb7752112c1240889,0x23844c1efee222077,0x70cf31134479470892,0xdbb8fd5d889e0e6622,0xd53b7622882c788a01,0x9ec453033d88a42ae,0x4dc247efdbb7622a0a,0xd88ac2a845515ec255,0x5a11da11607b115c17,0x228092c0d4c8d8e3a3,0x519cd2ba87363595a2,0x5ce1168508b20906d,0x841c141f5011280482,0x8be11170675988b62a,0x416b311545089a33a0,0x8408c0045f022f0117,0xa31b5088c602231011,0x443a0232811904c6d,0xc07d23da66b6a11108,0xc508cc283ffac21111,0x58089c03f0fd29a119,0x45e01f88d202234011,0xe5088d403f2843f0fc,0xac8d78138e87e2358c,0x24736a8cc695d435b1,0xd141f58a68f8f697d4,0x281774ee8b1e30dc41,0x11e236811b05422350,0xb31368b688de23c46e,0xd593130424238025a5,0x4457151f11c43bad7f,0xec4570227877aff5fa,0xf11c85422318d7e102,0xe239808426bf11b46b,0xdbba622611d01167d7,0x8d7fce135fc39c2069,0xbfed646b4cb6d4223a,0x19f38439f3842edde]) (by decide+kernel)
def stopd7_8:=stops 40 [0xbe2a10057041000ee,0x683e823c017c4220,0x7c00c1cbe080341dc9,0x7c65f2b9802f800d99,0x60c0251dc4c200be00,0xc3d8100947b060128e,0x67cbe080251dc0251,0xf06b000ee496001f40,0x1dd6002c3f8158007,0x604be4800604fe0960,0x240c00ee480131f400,0x77131802f9202007f,0x48015c929003b92040,0x5b0a6802f024c0179,0x32c016c19600be1850,0x3b8026987d073802b8,0x40261fc1804c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 936 321 [0xc38886038876016a19,0x3f01808ac622300e41,0x12c0720e1c44801d83,0x717ca1e847601d501,0x388b00450023c011dc,0x11ac070e22f011e414,0xf6038711b408f40387,0x41f3e711cc0711f008,0xb423e8a481e9f3e3b5,0x1f867acf9ce0427c76,0x474480023f829194a1,0x381aa120414a12046,0x768483052847d14241,0x2b98c76b989022b984,0x768ed6848519d50908,0x409102a84870243028,0x40788e890633e7a11f,0x4bed5070f42420a122,0xe7f6edda4f6c6e6f57,0x86e15f88ce1b891433,0x4a494c62460f624581,0xca263e31c247012342,0xd224804a448f15f4be,0xdd861b97bf6248876e,0x3d7dd7bf65ced3d954,0x42160d12487b2c1b9f,0xa04a4acb1c2498222a,0x49505ecb9ca7b5f624,0xe7ff694979fcbf0dc,0xb91279fc49715f624b,0x67a10a4bed3eca24a1,0x8d21485224c02a4205,0x29082f842e7168a6f5,0xd38e892c3da7d891e1,0xb00461340084d969b2,0x93233aaf6827a11d0,0x936139d674912685,0x24584893c049d09127,0x79539f3844d25212fa,0xf012a449b054d25351,0xcd2912805bf299a449,0xa115767cf6fedf8437,0x113091808816616fc4,0x290094604a21541c3b,0x624b8cf9c490025281,0xd81298243d07af7dac,0x542508127c094e1224,0x4895028e1b873cf63b,0xcf55cd63b42548f65,0x2b067acf9e84ab0255,0xfda534256877e3b5a1,0xc16b3cc4a81efd843e,0x12c0095e04ae15a12a,0x2c8242908684b111fb,0x2598acc4b0142570a1,0x7d15df425480e1fa3a,0xa812b8567cf5425a07,0x5764ee9d896c0b425,0x70023aeddc67e344b7,0x258cdf9bf08c413309,0xeb18348163a5769085,0x7204b711c62260abb9,0x384bb11bb8c4ba1189,0x8fcf9c2384b7033dca,0x5630610675ce25e08f,0x9e625e868e2cf312e4,0xe1555cc4ab05cc44d1,0x46798980334897e04b,0x10173130c098433130,0xc29d898a23aa0d7313,0x33e7130c7ba12f8089,0x38fcc72539e694898c,0x79d5252c54898012b3,0x50244c7092e626204e,0x167ce25d0ac60c2805,0x99003ab01a000c0c,0x9080450059f3b670fb,0x264812f86777973d0,0x41860eca507cf9c4c7,0x6ecb9da3a376eca7e3,0x18ed50497c66625e07,0x79834a018711c60aa8,0xcf9c269057653f1b1e,0x97d5c1a08aa0c1015d,0x5767ce1f68a68f8f6,0x895828247890a28451,0x898004ca025e0779f3,0x79f3898c33132c47c7,0xca11487cf8e968b2fe,0x4ecf9c4cd15213303,0xb099e267cf8ed484ce,0xe3b56134037bcf9fda,0xfc76b42688a48199f3,0x21433d88a6135a2fb2,0x9a62bdfbcf9c21284d,0xe3b426a0f79f3a4250,0x74d684d50f284531f3,0xe7cf8ed684d615ef3e,0xa1348509ae1e508a80,0x202527d7bcf9c4d815,0x76ec4d70b2312a809b,0xa136c551c371368563,0x84cf05a133014773e7,0x89a4135426e8137056,0x1dcf3134c7bf61097d,0xb602508aa0bec4de0f,0xec4e102700137c5509,0x8c4d8094873f44cd1,0xa137c08ac284e30271,0x2708]) (by decide+kernel)
def stopd7_9:=stops 40 [0xc7e1234c5f040130ee,0x7d91317c032263f848,0x77132802fb20fc0321,0x961fc080263f83004c,0xad0077040098ee009,0x3009c7709486007706,0x3b83001a13b804e2b8,0x3b829c3003b830a080,0x3b83001673b83000b9,0x41801dc40015c18800,0x60028ee0c0037cee8,0x3981060077001457,0x60070e60c0161dc083,0xe0b3045f05982007f0,0x1017c080203f82cc7,0x481003f900fc09017c,0x48017c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 1336 1230 [0x6880f5a134016b251d,0xcbf2fd09ac04d41542,0x137c67ad766d63b9f3,0x4db18e57e377542720,0x394679c6eddcc74266,0xe6158c9b773e7c7631,0x905989d033139c5484,0xbe29aedd963761084e,0x8ee29b1d63da38b1b,0x71e2750cf31368048f,0xaf1d2bb4842938ebb7,0xf30d8e966963cf3c9d,0x27688c4ec1189d60ae,0x89de2376ee313b839c,0x6f30d8e32bb13c0679,0x7036aafa1ed74e3ba6,0xeafc6ec24611c5835c,0xe63313c8555f13c42b,0xcf34d55f13d02bf989,0xea33484cc2108998e2,0x4eb19e627302cf3489,0xe79a7313d814709e20,0xeb9f12dacf309737ed,0x9f004f715426d848e8,0x42913c809ce3313e40,0xa13dc53b13e84690d0,0xe604e8027d8af627c8,0xea042748213940bf89,0xf3e7622613d009d804,0x1a5a2bbc4f501c3be6,0xb44fc09136b1ec6de2,0x59e84fe027e82bda6f,0xae705aa84ff027b8cf,0x19d5889ce2f7dfcd,0x30a0418210a0229985,0xa69d451b42357d140c,0xc12282848a082a9ead,0x2b1caf6a453d88e8a0,0x4bd77bed48be8a0e3d,0xcbe94acf32b059ce2f,0xefa6d6142430a10193,0x8a1412319be69139c5,0xdfb4ef7d359a96b6be,0xd1e8a183d142c57de8,0xa1c02327a7e462b850,0xc8d273bd08efa4dab0,0x2f6ac66f5a5760d694,0x1eba9c10dcac6ab599,0x4668e8a201deb850f,0x50a094842890214441,0xd1d724513090945f4,0x85f2a4e50a2a2a8514,0xbf7eca9a145c50a2c2,0xe7c3b7da45180113cd,0x9a5a38bef3cc39863a,0xa322b426f02e6d5b19,0xc198a3602539f14680,0xe7f9f68ee628e8cc51,0x50a3c293fdfb087dfb,0x5b68d97da5351d147c,0xf6291014840a400b44,0x1229184d68a3bd8429,0x9e4de79a4a3ab18a48,0x29300a429cd2292808,0xc79a1c3ebe948a4e12,0xce7a2948f7d14a057d,0x3212914ac26852a09c,0xf4fbc2278b6914800a,0x4b80a5a12914b01536,0xdf7d16fe0df452f091,0x135fd19bb137736f0c,0x90e1d21c38a6205300,0xfffd7f9b06364a6ebe,0x30de8a643d64b14df4,0x89be9a8d19e8a68053,0x9c014dc0a6c0535092,0x81b66da43f06c3a522,0xc5390913dc09be0836,0x3a43a6de297014b47b,0xb6d76e3ad010800840,0x42c0a080824182db31,0x14ec0a74192c6ab0d1,0x64def6c53d029e0262,0x82452c0967d9fceb3a,0x29f84dbc53e16f14f,0xa8202119f150424540,0xb3cc27a2a10084a908,0x19033e957a52af4a6,0x62773613dc71a0320,0x91045450915100a86,0xb7b3e29f0acf3a6226,0x3f3feffefd29adbc25,0xa20a6cc4db59b8db7,0xabb451302860141c0a,0x40a42051a028c04ada,0x2d09b7dbd8b7b5b149,0x8805430914f80a5c05,0xcfb7a454702a3048a,0x152c0a9408549042a4,0x53c30a9c054d02a606,0x6fb78aa4055102a801,0xe297014b45bedf9f9f,0xdeedbe837ef6817815,0xffbfd15bb0b7726f0a,0xb57fe606cffdb0dcfc,0xadcb5e76bfad821b04,0x97373f3d5d6b12d6b9,0x61a50b4ad69a6d379a,0x3edb06db379fb1bcf2,0x5402a9813e009c03eb,0x2421cf15580aaa33c5,0x29149c2452602ab849,0xb21342ac04e6f3d085,0x5e54abd5e54842948a,0x942548aa80553094d5,0x46fbe7b40e01e84294,0x80154688dd81bb8b78,0x8055b042ad0484202a,0x6c8cd97da4915740ab,0x4b10df5b86fafe3607,0x2f7d22fa2878f7dfff,0x10146c24a06fa67b7d,0x56002af8157825229,0xdbf6d22b1815880ac2,0xa4aaf13e409c22eb3c,0x460915000a7e15eaf4,0x9e8a840892508a8e05,0x5e94abd2909efacf30,0x5602aa8189084f4205,0xac8020482048a12a45,0xb9c05e857842cf8408,0x5b2f36a1f79e7efba6,0x5a2830ab9fb6c0cd91,0x71bad70a20050d0e59,0xfde7ef3f799b9b958d,0x9b78a8a054102978c,0x27e315985d4d4a4565,0x127a908ab40292159c,0xd4da634c62b4848ad0,0x548ad41294f8aca2a9,0x156c253753525fa524,0x94940840948ad60a9,0x610aae0a7cf8ea456c,0x42420804202fd25fa4,0x948aca121e1484215b,0xf8a60056f02b70ba5a,0xa69dbba6222fa2ae04,0xa1220ebfaf8ae01210,0xbb837826fbe737ed6f,0xda5cba4b974e84dd7d,0xf439afd36f96c86da2,0x56509f15c427c52609,0xf0fba5a9021001080,0x22ba015cc24572093d,0x7c5310113a5b48aea1,0x760548aba1292e5c22,0x7902bc0f522bb84a45,0xf40af8057b02bd0f45,0xba7c57e09f4972e915,0xd6ddbee0edbe5b21b4,0x5bed53e86b427ac337,0xdd53e92e5d24fb7d33,0x5270913e809c426b3a,0x4f8afe13e5d25c227c,0x6d22c0048ae4056815,0x15782431e2c08a4e8,0x63416bb77c0b522c1,0x1d9c6eb1fb1c4edd8b,0x82b1e2af88f19989c6,0x23c58501aa0848f8b0]) (by decide+kernel)
def stopd7_10:=stops 40 [0x447f12005d120400fa,0xc011174080223e8100,0x7b022000ee040161e,0x18897c101003bab020,0xbe006365e089802f00,0x600aeac1001dc00874,0x56561fca0a0161fc18,0x44402c3f800ac97c00,0x718e80587f088802f8,0xe2c3dad002bad00587,0xc0074cbe080161dc00,0x3877040802b89a4017,0x2003b8204a803b8200,0xc02815c100503b83e4,0xc104dc01dc1000b79d,0xee08002bceeb81001d,0x77042000ee08002dc,0x66840]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 1196 1382 [0x8ae6122b7015a42729,0x85800d3d0f0fe01a94,0x401b9e6123e2c304a6,0x5880948b0e0a96aca9,0x39e7efae77a9162424,0xab4aec58b0edd8b141,0xdf4e3a916d3adb69b7,0xfd5a423bd77b58fb48,0x58c11f9a73191f5ae3,0x11f7641b5d9eadac7c,0x18b1c1290bbac7c58d,0x7849fed48b00285741,0x7fb63f1f160025742c,0x48ade234c691640252,0x3cf43c3f7f6a522ba8,0x49d694fb4a68a91644,0xe7c7522c984a459205,0x2ca0af69f69ad6d773,0x1522cb0f7d165426b4,0x89a8bd29084597154b,0xb15a82725485212e70,0x6057ddfda94b66d2dd,0xc78161824581093d16,0x252c549fcd48b22122,0x70e54936ca3691664,0x2115d80ad61291668,0xb3803e9bfb48d08b36,0x2ce808b2405870108,0xb3e022cf0084dfc59a,0xafd738b40026ff9f38,0x2bb815c40ada056c05,0xcb421df9bdfb4857f0,0xf5d96bead2626a45b6,0x3142c6816240b0a2bd,0x321a7e34d768b28059,0x9168424a1ca2bf3e7,0x29487cf9c38b3205a2,0xe43031c6eddd311304,0x15a1a36e7ce33d967c,0xc0568168c0459b0108,0x9f3de8d281f79e7eea,0x3e7f65609efa36bf5f,0x6169035422ce0281cf,0xa42d28248179f3e3b5,0xbf79f3848f686e44ee,0x4c022ce82fb2c79477,0x87168c520dce10c78b,0x76ceba345a70dd3483,0x1e85a501c838716900,0xcf870e5ce50e2d300e,0xc05f00feff787f7b3e,0x9b5607de79fb045839,0x730b500e3a8f6e7cf7,0xc61be7ceb9b5cc2d48,0x2d00281cf3e7f79fbc,0x3fa52cfb3f9cacfd42,0x202ca84a482916a810,0x602fa1fe8b5601fc0a,0x534eddd330b5a0a42d,0x12019000c805ae0908,0x88344dcf9c3874a482,0x16bc0b2a00a2095b02,0x1e2cb0a4a40a202d80,0x60a7816cc0b6405b11,0x9d93b762da8762da07,0xf7eeb1f5cf3963e638,0xbb8f16d8662cb02e61,0xa0fe916a8245b71494,0x65c2522db848b62027,0xd2e72a420bcb9cbef1,0x58402a03d040401c83,0x41fd21c3a7d86feed0,0xf68e6e7cf78b438749,0xeb252c13d875bec9ad,0xdc04870e94ddb9f3fb,0x6379f3968d16e42522,0x1f3e7165c26bef57a7,0x1cfeff7872fbc5ba0,0xf3cddf77c5af19c59f,0x5a10a42045ba0efcb9,0x622616c011173bbf68,0x3ecfe757e7ace2db0a,0x3e7cf5f68d6e70973b,0x71bb774c44c10a539c,0x71c69c37fbf2248c0c,0x16ec0420578681b463,0x9dc3776efdfb760578,0x84eb8fcf3aaf758f09,0x8c07380bf11e2de00,0xb6c36f06ac0fbcf3f6,0xf83985bd157516da75,0xb9ba88d72e4d08e616,0xf79fb31da50973f799,0x7a86b6f578b7e06073,0xe2de0a622616ec110,0x55e1d5eaf0e54fa87a,0xdf46d14db55a50fdeb,0x3a86d5c5a2e006e5a1,0x438b8405c1050e6334,0x2d6669b567fb7dbf39,0x5c315629560d2b3fb2,0xc0387617145330b880,0x42e40aab0b8e0610b8,0x66172c7a2e50f45c91,0xb836a42e386755b11d,0x910b9c05cd02e60094,0x95b6913367ce9e1183,0x90ba003876a6173c15,0x71aafeafec07284f6a,0xba20633d2d865ac52a,0x3d174c50ba429366b0,0x8446295585d51e8ba8,0xba5603983327846175,0x5da71a4afe5be34bda,0xab4e33d0d66861b567,0x75b744fb6bda3c5b49,0x70ed1d17007a2d38f,0x17600ba20a10c6175c,0x42ed00e1f23acc2ec8,0xdc1542ed8a77bbe9df,0x71facd0588550bba05,0x2176c98d2c79c8ad6c,0xe69e0d262617480b90,0x5de0ef177850bb628d,0x817800bbe353659b4,0x54bf2fd683986d0e2f,0x402f18aa17880778ed,0x477b563a9f4597e85e,0x5e702f30d2dd0bca2b,0xe6dfb6c5e80105fea8,0x30bd6085ea042f486,0x80e1cc56cbe2ef017b,0xf0a174c0b9212462f6,0xaa17bc0bdc05e5142e,0x7c57f02f8015c4575f,0x9a886d9ed0fa95a5d,0x85f402f98617c80be2,0x2fa8a17607a2e60f4,0xa2fc817e050bee05f6,0x77c0bb80c169dcd315,0x87f78bf405ee02f301,0x122fe00f6fb78bf603,0x168c04294875cd8bf4,0x402e50a1db67348387,0x38bfa0387aa0e1d85d,0x87f78716845438bf80,0x1eff7d59ff7]) (by decide+kernel)
def stopd7_11:=stops 40 [0x2a770074570400e8ee,0x85e4b70c2f25b84002,0x3f8bc9a2fc20bc97e0,0xbf085225fa8f8fe996,0x397e0a00839ea52268,0x1071c5f0838a2fe108,0xa3bc226797e99a10bf,0xcf05e3ce9a2fc20839,0x6f05f78d05d08f05d0,0x4f05f78585f02f05f0,0xc3e4c0c6c7e78345f0,0xb597a6060459f26330,0xc0c3e4c0c0bd3f460,0xc987c30f9303341f22,0x3e5218187c98181527,0x70c2f46ec617a6064c,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 733 1456 [0x431a2ff0a6226c9167,0xef67d9f0e1d5e2fd0a,0xcd0fdff010000803df,0x817647a2e68f6cf6e2,0x917bc0bce05e002ee,0x8eac5ff01c3f76c5fa,0xc918000521c39522e0,0xb691808246010962fa,0x748f4bef0feff7abfb,0xe2016400a90f410300,0x5a02004870e9064802,0xfb7da45beda4ddffc6,0x1c3a57d6fad33427b2,0xa4b16998d39da7db52,0xec11071708074872ed,0xf287a0e3018a622616,0xcdc55a10abd5e1d5ea,0x43a12d0e2ea8172c59,0xbf6596f2adf6f17fc1,0x486e30202d63acd6b7,0xc9e254fbc93d0c3089,0x5b9def278976637c9f,0x74c74607b1d65b4646,0x29a302818c3028ab0c,0x8e2f82382119eb327b,0xb274ec44c9c30d8be5,0xec27b5178c0833ec96,0x5ac869475bf6fd7d19,0xadb9593d8ed618141,0x9e8e5bd8cd596e303,0x48f79dc608149c607,0xc162860a013d557e3,0x834788860c054eb5ef,0xda8ec934c60e1e4d31,0x60f073c3050afc758a,0x4d318444c88c200244,0x69e7860b1b1d49f33a,0x613030902856234e15,0x4307809e18e1830148,0x5218542698c2823119,0xc300617013388c2c22,0x863860d051d61b4b98,0x8861409a7188c20027,0x74532c46161188c320,0x38a65f0488c343c9a4,0xc6a6fb09b188c36089,0xc1c061582d18518a69,0x61c11185004a184410,0x1874126b093a9269c4,0xa2a610931878462113,0x77718185b8477224d3,0x198b6ec30f80f8467,0xc623031106618840c4,0x778fcb6e31206b78f1,0x9daa8ac9d38c0e1384,0x3062b934d986386250,0xe9a6c5f158a1faa631,0xb43040287c61f0c103,0xe5a189c317c328279a,0xd5ab6e30307718a067,0x94272b15dcb6ecd1e3,0x15818a854862905618,0xc1223c7a4f9fe7ecc3,0xc401c31608e3148f0,0x6a74e3168ab860a0e7,0x84e31702a718a83abb,0x8818c0274ecc73c317,0x33054fc3190aaaa631,0x33c31a873aa98c6806,0xe70c420ae18d82754,0x31b8a19e18ac56860b,0x15339e2b0c266f7cb4,0x4d52673aa8a3823b5f,0x847574d4e9c6220e08,0x9098c701638b454f9f,0x8e857c9d3943e54c63,0x59fd6862306f3784a1,0x317d58e5f04f6a2f09,0x6691337a3861fbe9cf,0x2a748c12deb96d4ac,0x9863b154e3c7094318,0x64d318f079]) (by decide+kernel)
def stopd7_12:=stops 40 [0x187e863030fd5c30ad,0x663a17410c0c3f4118,0x408c97621715621717,0xbb1008c1e6203183cc,0x6607a4bb2860ab2860,0x415642260bb0820c1f,0xd994982ef408c976bb,0x92ec3242a4bb0c97c5,0x69182ed204307da40c,0x30bb18530599814d2e,0xd96eaea3f87a8fe193,0x1bb345f841bb2fc10d,0xc12e2fc32e2bc3cc7f,0x971a2bc22e2bd72c2f,0x1e657ae0f52bd75e2b,92]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 694 1572 [0xecf2dc63d032df35b7,0xc7c089862714c31304,0x431884e72862c1ef30,0x800bde18fc044c6371,0x4c37e4d3190412698c,0xf8632149d864215963,0x3f8643045db18ec163,0xcd8c82238c881ce4e9,0x191410c70293d656d2,0xc5a3e3b2a6d47631e0,0xd3191c5623230afcf0,0xca5b411de72d75d8f4,0x1629a652354318088e,0x4a0122324809119205,0x99f1c325808ee934c6,0xc9a164464c013c3188,0xc638e4464e11ad2698,0xb588ca00a98c9e2354,0x4d388ca22be086fca1,0x593b6826655bcf3291,0x3cbaa18c8462329009,0x4635432882c4648032,0x328de79c6232a0194c,0x66c623230cf3195417,0x6232b81958044ca3b2,0x5319380c920b119604,0x588cb406531119645,0x5363caeea98cb8065b,0x89e18cc44764adabb9,0xa4d3197426996232d8,0xf9e18d07c70cbc2a3b,0xf1e9a632f8ac465c15,0xac466009a6322cc10d,0x4704db8c462657648d,0x9819280cc222d91b46,0x4d23a32e8198846232,0x7cceb458ac4cb431b0,0xe3ab179431b82fc742,0x7fdfaa2c42547dff7c,0x275f0497a699c76bef,0x61299368e8ca2f9982,0x146a8a1bebea917c9a,0x169a3b226c63528c46,0xed30c703216953198c,0x8c1470c720e5640d18,0x6afba7cf8ed5329119,0xeb453e7863a193e3b5,0xd18432232a2129861b,0x8939e18e091ca163e,0x282c267129633200c3,0x3cb128909eac4e7a33,0xb1196017d1c278bed4,0x5b63cd2c430c22427a,0x98b89718c78e512e2,0x8965a619981cac75a3,0x5859c3489329269971,0x38e18ec14866803338,0x98cd20a4f22324009e,0x9e79bb62335819a826,0x2c649159e78e3466c1,0xb8330cd22259633682,0x6f0441d458a2335819,0xc6da1cd9a3380664c6,0x4a0431e05859ab48b3,0x4191269a4a19c41686,0x93484cd119c8446690,0x33a08c5324d250ce61,0x18f474f849a7454ea4,0x804219d41ca192c2ca,0x16633c0cc67715219d,0x219a00cf20a10cea06,0x588c980a7863863f05,0x4588cf6134c67a045,0xc800610cec0614467c,0xd3a193456a233e82d0,0x1275219f846233d04]) (by decide+kernel)
def stopd7_13:=stops 40 [0x9615e09715eb9e7caf,0xf0c95752ff3064976b,0xe8c7f0c90f32fde847,0x4bf041925f860c92fd,0x97e5aa3f9dd8fe1032,0x62717a18c4e3f4308c,0x60bf2411fc312097e,0xc7f020c60f73028bf2,0x821492fcc0e2f81181,0xc0d197a61c17e2923f,0x860fbb460bf4d11fc,0xfe1065cbf081e65fdc,0xf302125e98745f8cb8,0x825772df7182fde947,0x1e9c7e579185e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 597 1651 [0x9fc46299044f2c9a42,0x6633b8224d3a2a7521,0x1cc9b48e1a040d0006,0x820433d08c52b613c3,0x1d14eb14d388cf8086,0x224cbe0911a0c3269,0xa71a9bc678058a6342,0xb1aa28eda5a31dc629,0x11898d0c0a9b30d0a2,0x9c4bc71758d4468705,0x43428a8ed0d8944848,0xd32849971896f1d4ca,0xb89634404cbf36ced4,0x33d188d140a234484c,0x2c26698ca8b6ccd896,0xd84f04724f4a1e3458,0x4614430ca909158948,0xc4b0948db0c3185b2b,0x5c4b0c68c0191c0e25,0xe01a26ea234682d91a,0xc85ba76c6dc2d94468,0x868f0c526a2b65652f,0xce72437d89b52c0dd4,0x5e1a400d1a0a575b57,0xa47a3bef6c2d8c4a,0x37d81b521a440618d1,0x83efb711a4817d18ac,0x89681ba8b11ff8d260,0xa205274ec9aae234a0,0xdebcdcfbcd8d2a2311,0xeb634701a245be6b3e,0x4902fd188d2035d686,0xbe7987dc6d9315c623,0x259634b0ccb3cd9,0x3cedb798d2e333748d,0x1c34c8d71a34c0cc3f,0x1eb186f9e630dd8363,0xf1a28669f4fe798d02,0xc33cc329bdc6f3b7ed,0xb6f31a6844eb7e88d2,0x6634d8666aca4621bd,0xf1c6cbe5ed95dadb46,0x8b5718e3d71a5f4625,0xbab92b5996cbda6d31,0x17c54ce79a8237bd65,0x86fad346663131a0c3,0x6e31289b3257589535,0x75c5294ae35acb43d8,0xa62ae234e0d61a6fd2,0xac54c93aa1a7036aed,0xc22a65c625bc753d59,0x4eb449b25cdd6b556a,0x4687d76c69d1189751,0x6609559b208ee91af5,0xb228f1d34cb43136aa,0x25a6984a64e63b54c2,0x8107d56d34d61269c6,0xb9658d3e225a7511a7,0x53784497c71b18e4e4,0xf39c11aaee5f553afb,0x7cf8e08d11dcb4e72c,0x1567]) (by decide+kernel)
def stopd7_14:=stops 40 [0xf1c5f09f8a2fdea477,0x58cb73bd1fd34c7f13,0xf841632fc10b196e18,0x81312ec4bc7f163345,0x176262b0bf042625f8,0xab044f855862fc2ac4,0xb23f8558427deac7f0,0xbd0c71f9e06397c5,0x97ef0ef4bf48f0bb79,0xef04bcbf3211fde190,0x2a4bb1a51fde0d297,0x9e13e09e17e19e17ef,0x1e17ef1613ef1617e0,0xd13ef0d17e11e13e1,0xc0f172f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 605 800 [0x553568bf3c103b9f1d,0xfd7d19984f6a2fc933,0x9e3b2309d1c21bdbf6,0xde2ebe1a8006195212,0xe2c4e7a50f1a841611,0x144c4766a494f8a24b,0xa8c0c0f1a881613d57,0x54d5c18611233c53d1,0x4bf783897e2fc5b663,0xc9486a503520084c5c,0x4b0943538aa1a98142,0x31d9a08e290d500b8c,0x46aa045f0d522b49a7,0x3548a738b2c6ab045e,0xf9a4e3568220c6ac0c,0xaf09fbc357088eca74,0x635884c6b009132f86,0xcb0c6b203570a4f92a,0x505744b1ad00d66030,0x78af8e3b2e70d6c06b,0xbc35b81ac8061fbc35,0xc93d181f10cbe1ad07,0xa9061a525f1448cf55,0x6b8035902d0d602a59,0x61286b1070b2b0830c,0x8646b915f7381c4b89,0x465b71aec7b94b71ae,0xd7c1ce1af404f71af0,0xd820bee3600221afc0,0xb0c0d843dfdc6bc118,0x30afbd6dc6c5036201,0x208b236401b1c39c36,0xd961e7bfcb71b280d9,0x67070d9a1c36607110,0xdbdb8d762dc86cf043,0xf55c73c71c368028ec,0x806d31ef0da406d11e,0x738b551d91af07b8da,0x5c1173f1b5867e36a8,0x157175f39c35e80f1b,0xa25e386d81e8f1c6be,0x235f821b64178a92f8,0xd2b1aa05693b0db40b,0x43540a1b0011274e58,0x12e23a7590db806db0,0xde0436e848435402e3,0xd820ae2d153848c86,0x8d960244e754863861,0xd12cb1b800dbe0baac,0x6e3037101b84786dd0,0x6786d10372021b3004,0xe1b08386e50e75272c,0x51d97386e70373008,0x4f15c36c049e2b86d2,0x181ba00dc23c372870,0xe519fe7e366873bc37,0x6e903710f0dca0e386,0x9d5f0c765ce1b0c38,0xe36f019436d02c8d9c,0x10d88086ea1436a8a4,0x410dd60a43698ad646,0x2b43760a1b6c24a1b5,0x24f54437501bb40dc2,0xcfce3a37502e7e3678,0x14110dd406ee03710a,0x1384acfc86d403231b,0xef073e67968ec6d01f,0xc9a63780ac46]) (by decide+kernel)
def stopd7_15:=stops 40 [0x3f42403c7e828078f5,0x394f173d0f17500f1a,0xbb1008f1e62031e3cc,0x6787a4bb2878ab2878,0xc7d883c68fb0820f1f,0x922862fe91e2ed2043,0xf08f17e40f17e48a3f,0x31e3dcf0a2fcf06f97,0x8fe11d1fc474117e08,0x11e587b9e1c5f023c3,0x123f984ac2fcf382fc,0x31fc90c217f68f17e6,0xd087a81fa104bcbf24,0xe745fdc0878fb3d40b,0x3f9919a2fc21e34779,0x646]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 509 1777 [0x372571f6d0375f66be,0x97ce77bc51c7595ddd,0x63559a8b78abbff3ed,0xf1ddd3527c72681bcc,0x4649f1d1e63cd7d939,0xa2c708eab57d977c70,0x31aaabbbd6d55d29ba,0xb4fd49bafb3577bd5e,0xde037de7adcec95d31,0xd5cbeca57ecfbc9595,0x6dac7e3365e91d9f97,0x9ace7f9f97c35f4778,0x9af8eb39f1d949f1d5,0xc4f9cff3f58e97e65f,0xd3e7decff3f2bbc868,0x63f5e53b790d22dd76,0x6d3cff3fcc534e2bcc,0x1d594fe535ab715b13,0xab2f28ef29b58dab69,0xa7098be2f25b5cfc23,0xf213d9094e77c37f21,0xbb8d961cb2c92d6c30,0x19166ea2c5e5b724b5,0xd274e1e4aa93a76c86,0x6f3e93a764de497b61,0xf6cbc96d5986fcd6f0,0x8dbcb9bce779ad60dd,0xd69c74430cae32df9c,0xb3e1ac279ce2fae3bc,0x9612dc35b9d5f6a6d9,0xf7196fdb91b6bdbc0d,0x82128ecf9cd77bf790,0x76fb9db5b4a5dd1b73,0xb9c90dd836cdb73b0b,0x2dada499b61b9c1e7d,0x16f63694978c71fa0d,0xb371def056469b60de,0x9ce19efd068c76c6d9,0xed60d87b1b4a4bc35f,0x85e6b42179cd8d3179,0xb7290a25c4b29449b5,0xae6d93c6eaba3645e6,0x169ab3e6357b7d1b22,0x284d9493f4feaef92b,0x3d116cb451b66f35b5,0x92a1ad3f98d60df56d,0xcc6b06f2b749d3b117,0x92cd63ce7f54cdb0db,0x232e318f1f3fcfe23b,0x67f9f9496b73]) (by decide+kernel)
def stopd7_16:=stops 40 [0xe3f026100f3dc78bf,0x3ffe1bff0fec0617a3,0x97411817e09816e2f6,0xb0185cb00e52e580c3,0xb0fc55b0fc5db0885c,0x7976c05ecbb60a4e55,0x2cc1302ec3302ed81b,0x2ed81c2cd82c2ec130,0x1401013cd81a2ec230,0xbb042025d861012ec,0x809a2ec2080976202b,0xad885e91c8fe4a63d8,0x2dc2b4e16e082b4b70,0x3f9ef8f634e3f0257b,0x9aa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 808 1825 [0xb9bc9336c32cb96592,0xa7297e19e947186ea2,0x5f17ef16394f269a44,0x91e9ecd7e3bce6d477,0xad394778f4d3cd6391,0x532b2cf357c5193a72,0x3be9363dd8c4f2c5f5,0xab0cf0c4ed51de8b4a,0xf31cd631e1879291aa,0x89d2b39f1d948ed934,0x58e631e9a7909189e3,0x621132f963bd668c77,0x9738ac6671aa6ccb5d,0x13087de7cd9477acdc,0xd5c723134a7d1f47c1,0xf37eb34a6b8c6a9956,0x1db3571cc5eb8d4699,0x9239c9ec8cf8ef55af,0x382354771e9a79ac72,0xaca3bd5ab1cfcf55ae,0x13cb1b2d1dc2324774,0xb3e4d3c84f6a9d5b2c,0x9cf8ef71ad1cdf13d5,0x77f0363ddb269e6bec,0x91912cbdb23bdd6b1c,0x212398b35631f1e9a7,0xaee7c76423b64d3cc7,0x5231e9a79ac5982279,0x724619178d58e42472,0x9b18eeb1cacf55867c,0x53289d9373be56c624,0xc4cab7aea9b345758d,0xc532c6a9b32691c589,0x95308ef99b58e5993c,0x8ef95ac5332c462658,0x1089ca69844a4f0c64,0xa3a4f17d081f92ca67,0x34c226251252392c67,0x6327004b059b08e2c5,0xf1c012c7d0d012c009,0x34c93693db4d97c55b,0x9aafeb8e6bc4b20df9,0x2534f258d521139ad2,0x12c00960226d1e3a47,0x963e44a265f4b10890,0xb9e2adf477d6d69980,0xd61804a036dbbe9a79,0x49b651b08d79b2b7d6,0x1acab89712d88b71cc,0x32b1538c37b27564d3,0x2b2699593c96996231,0x303fde012c7bccc913,0x99197c523f8226867a,0x2cbe089c97989efd8d,0xc54c6a7a50fc96d1d9,0xb23f044c4a25e38b2f,0x5611b312e258c6fbda,0x158460acb8c4b78eb0,0x7e39dfe3b846a8ecac,0x518d5463471dead58e,0x98b2c63bfe0d67718c,0xb431cffed577296589,0xfff4840ff66a830d98,0x18754861d4b2ae213d,0x7fde297ef16585758e,0x10dffbdaef95c59653,0x1231c5f1be1865f162,0x2344772f9ce39eb9c1,0x4b8ddc6e56086ff1dc,0x3e38234477ab38b704,0xd3c51bed6b047559df,0x1606]) (by decide+kernel)
def stopd7_17:=stops 40 [0x10a4cbf3a11fdeb47b,0x7ac008b2e4a4cd17e,0x221ea3201c3d410c8,0xe044347e848110fd05,0xa00e2fa00a2fe1402f,0x3d425c116e0a00e3d,0x3cc1400fd3d4ce414,0x500f7050111e64814,0xe1201c3dc140347b84,0xc97e9ae10bf8070d1e,0xebcd17e1201a3bc226,0xa6e01a3dca5e01a3f5,0x31efba016fba01a3dc,0x316e1de1851ef083bc,0x862487cbe30b1fc624,0xdb1ec76c624bb21f1f,0x6254acbb1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 471 877 [0x903d8e77f8ee11aa3b,0x1d6457c31ae3b2c11c,0x234cf86ecd91d640c6,0xa305f56af875a1f0dc,0x758e39b84e3c70c3af,0x1c75a1eac70c3afa18,0x8e5f5b97d57478fe09,0x78a6f8473beefd4df,0xf19ea9be18611df1ce,0xad82ba397c109e77dd,0xd6010613c39c82bb23,0xb7873a192f9ce0cbe1,0xc361d442698eb83de2,0x1867de66f79a244de0,0x7198cf4607963a901d,0xd6fdbe5123aa02b874,0xb404f6a1e12cae8e51,0xbe1123ae8a963a481c,0xeb602471bc8478f6fd,0xd0584704a58ebc0b70,0xa5009e18e49e943c75,0x3faa7be0c32a7c9123,0xc0ff44484a7821f16,0x23a50894b4e33d1d78,0x2a7de74770c8e9a611,0x19e840f09e1d7c7bd1,0xd192f8647f7fdf089a,0xa69bbf1fc1865f8874,0xff061a5df77fc3a70c,0x6587590cd977ddf4cd,0x31d8079830d875509b,0xc7600186996eff830d,0x8ea01309ed43d34e31,0x71bd0470c32a430ea5,0x63c726cc4a58eb8024,0x74959228be3bbf98b4,0x847085169e8ca1d844,0x6a31e258e50b2521d8,0x3b188f9c4f4a1229ed,0xb6e189e9731d9047f6,0x791647650105f9e7ee,0xde757427bf96e3b301,0x4cc8768043b38381cf,0xc427b545f9e8ec6238,0x5c88ec2167c76623b2,0x238cf6588ca4d31da4,0x894f9e8ec8]) (by decide+kernel)
def stopd7_18:=stops 40 [0x9345f841892fd4b47f,0xf42077d03f536c7f18,0xc34bf086165f877d02,0xf840ef34779868fe10,0x22192dd5f47f57d345,0x8fe35a08b7084325f8,0x2fd3747f1ad34578be,0x51fc7acc94bf1eb17d,0xdc7acd17e107acbf32,0x679820eb1c7b3d8822,0x67b82441d67992041d,0x85f820eb347b84041d,0xe8417d2fc7fc7f1ff0,0x81d668ef0f9081d67,0xb347babf8feafe68bf,0x78230bddc1d65bee0e,0x6bc617a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 387 890 [0x423c738433d88ee4bd,0x488e41be01d9c110ed,0xa4c7680443b501943b,0x430319eaca0df40c2,0xd6837f0c505e51c37e,0x11c8838003b582229e,0x3a1c08890ed42a876c,0x8226a9070402124f5e,0xbcf476e11c215263b6,0xdbc040949a7b5a8c78,0x53f7aa9fbc71c1c281,0xf7d8fa3ef443861189,0x27bef45a7a1c38f4a1,0x80c1038ee03d0c32c4,0x43c6a35561dc455838,0xa662e5c7731561dc85,0xab0ee62ac3ba0297a,0x506081cac3b982e3b8,0x302c0ea1e351a18c1c,0x9761dc830ee42ade0e,0x1461dc854bd463556a,0x8775031bc1c6861dd4,0x97dac4e7b517b0ee61,0xd1dbc57da8bc21f7d8,0x638eec2395d6fdbe13,0xc2a2f4d3f4b1182f09,0x97d286f12fb109e8ee,0x111ddc44e7a5f7bfef,0xf03b8077c30e3f838e,0x3038720183b0ef0038,0xc50e3bb8a878d46aac,0x87710c1c88ab0ef00a,0x203b8861dcc30eea19,0xb98661dcc0ef019839,0xe718a17a8c6aad52e3,0x7d4d3a8bc774110c32,0x947477916f149e861d,0xa8a997c54d67939693,0x9e953a460e4c5499a,0x77a05f6a83]) (by decide+kernel)
def stopd7_19:=stops 40 [0xf3457861af2bc6c47f,0x7c5fc113e2fe18bf1a,0xf8a797e9be3f8bf842,0x5f8d897e17e17a5f85,0xe5f94c8fe17e5325f8,0xf86a96e182fcb70c17,0x7e082fc9f0417e5f85,0x17e5f85fac27c2fd61,0x7c2fcd17e102fc9f08,0xd8fc7b3185e85f9a2,0x7008b3e730ce07c8ce,0xd430ce07af008b2e46,0x1fa106703f46700d53,0xf85c0bfe138bd19c0d,0x6e07b86e138f5e028b,0x7bc0717c1b80a3de10,0x3807e9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 410 916 [0x54877b0d18b2cac8c2,0x1df414a69e682f1df0,0xef82a43bf0085e2cb,0x59290ef80877a154d5,0xf8b5bc30ca5c477f0,0xf044d7d5704f478015,0xc32cbaa0c3a966a45,0xe2d16ad0618c2cac2,0xcdef39c3c101e0411c,0x878303bd82964bf317,0x8c59e3a3c2021dec14,0xdfdb243c282843bd86,0x1dc91165f8a5c5adfe,0x8827888b2ce7ab6fef,0x5f0f040878605b1df7,0xf0f1e1c543cbf79397,0xde18909e29673c73d0,0x803c28085958938e2f,0x2cbaa1e104c2cd4878,0xf101877c0443c4022,0x3c180843c402cb38e9,0x186318a9da7b577084,0x7f1f84f477915f6aee,0xaa2f66ab878901f2b4,0xd8b4cc33c11934d823,0x90c103f9fe7e118207,0xa3a33e7c372d3cf478,0x585e2f28ec78f5aafa,0x15c33d09e091ea8236,0x1061d64321e2856863,0x878b0c128b1e831de8,0xa19f1959290efe18a3,0xc6862261e30061b0ef,0xc7062d163e4899ade3,0x3c78667fdead64e3a3,0xed43f36f26b7dbc9b2,0x1658f002df08918e09,0x3a52e8e31c3c381e18,0x19878205494f16]) (by decide+kernel)
def stopd7_20:=stops 40 [0x11fc804217e347c0bd,0xf09c0d1de106c4bf20,0xf0347eac08feb0268b,0x2f54c47e109e05e884,0x5ea708fef6a3fac18c,0x7f1991ec4ec7e1861e,0x4812a5f880952fc80c,0xc2feb04a97e12a98bf,0xe3f9e18ee7863f84a9,0xcbf042965f96d8fef6,0xa59c2fc52d617f5852,0xfaf86283b440c507e8,0x507e8c5098fd483141,0x4a221fa3141c3f6b0c,0x7ba8e85f2888b0fd0,0x4025]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 426 932 [0x5982515830d827aa2f,0xa927e91dc8421e406,0x8790010a2d162943c5,0xf201877c043c282cd4,0x21df0110f10031df00,0xfc0830e613462cf1d2,0x28c186562d545f418e,0xa7c70f222e7c26619e,0x7046a90f220823bd48,0x3b54ededcae4d32b0c,0xcacbc2ac4a984a2c66,0x58b55772cb384d18b3,0x23b84a28d962bb8619,0x3b1dd1e4847f8ee11a,0xe5404f47940e8f2602,0xc704688ef561e58471,0xc4a26a31482fab3be7,0xc9008f2e0a7b967728,0xf322316a8e4879803,0x5551c8f262361e6813,0x23ca08c79c012879b0,0x4c3ce8f4723ca80d47,0xe5c7bd1c8f2c02c44c,0x9a8732a25d5061ec21,0xf3c2a820773e114308,0xa8d0691863b9c0ea50,0xc8c20c366286112113,0x8c4879f058ed18b5ca,0xf422aa5f91e8011716,0xc4499a391e74136638,0xc313269e487a2191e7,0xb7a29a13587a41e1e8,0xd2819e2b168adef0ca,0x10f4e0987a61554f23,0x4c1e47a51591ea033,0x591ea811be1e5887a9,0x8f5207ab1549c7580c,0x27a3128ee5d08ec861,0x54e3d1028ea698f301,0xf163fa391eb0787ac0,0xf5c07ad1e]) (by decide+kernel)
def stopd7_21:=stops 40 [0x7a4bfd4a0bf28a0af,0xcbea4a0af7ca131d6a,0x76a0717df1415ea027,0xac0941eea1c15e4941,0xc296ea663da838b0f7,0xbd1fdeec7e7b91fc12,0xb17599b17c2be38be7,0xf045b62e822db17d99,0x1b1f817ad8be5876c5,0x6da0fe1031b1fc1063,0xc906363fac0c6c7f0c,0xc7f0c6c98fe18da61f,0x29a97c31b1c3fab0c6,0xbe6ca6e5f363c72f9b,0x1e31f9b05897cd94e4,0xa8d8be]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 629 955 [0x9a133d18947732f08e,0xb81538f480a4bd34c7,0xe4e9d8934d83bd1e1e,0x392ff443be14c4c44d,0x2c7538f4a2bead0c37,0xa08e1e980c97861947,0xc0c71c743bf0e84727,0xb8a9c7a7011d4d31e6,0x78f380638a3a1df897,0x823d082f2a71ea0049,0xb7edf29efbcf309e87,0x471b9b8f54027a3d00,0x4d38e113a4f43c21e8,0x878205fe8497c7292f,0xc7a10123d504f48abe,0x638786238f5a07ab11,0x61e3029be3d781ebc1,0x44235cf55ba3823547,0x2213da87d5ab11ec0,0x2e756386184484f0f6,0x2f8a24a79230c0ff55,0xe77a1f7383f560c366,0x55d086ff2dc236bf5e,0x978eab3bd704f5c1f7,0xd5f43fdf5de2a4be28,0xe3bb867b6fdbee8e91,0xf641c3d88ab55cf18,0x3447728fe3fb7ab047,0x641c3d98ab55df1dc2,0x74e3bd59d1dc13d70f,0xede3f8feae84372b1c,0x1ed055d586e30f8287,0xc0c7708d11dc7b501f,0x1f1ed055d086e56187,0x378ef1878901187b60,0x51d5639e8c77ab1bc7,0xa31dca3f8fc27ae2fa,0x6de3f8fca7a1f738a7,0xbb1047766221edc04f,0xdd0b78e3dc8b71ee05,0x6ee771eec06ad6f6e3,0xbd16ec31001ef039cc,0x3df86b7670f7c1987,0x70f87c62101f7387c0,0x681ce6b70f8f621ceb,0x1addd1fc7e31100f8f,0x8c4603e3d908e38f82,0xb50e735bb5bdbb5bbb,0x6f6ed6ec3e10377387,0x8df1edc1b9bb9cd6ed,0xd086e11dededca1f73,0x63b537abbdbc7f1fd5,0x199a383e1f1f0c14dc,0x777773addc1f0f8f88,0xbdc3e30738aee3e28,0xdede3f8fca7a1f738a,0x7082f1f1c17da8bcdc,0xf8fc85ecc51c577b7b,0xc2f0bbbb8f90020be3,0x28bdce8e1f7383e319,0xee3e28777426be3f22,0x13b975f5771f203bfa,0x761f24545fa8b75169,0x7d747ca1ed5dd9a7c7,0x6809e8f981d1f2c047,0xd48ed45f561f387a3e,0x11d1fc7e33]) (by decide+kernel)
def stopd7_22:=stops 40 [0x6d28be6da0be10d8be,0x1b17cd82a4be7cd8be,0x9317cda617c91b17d6,0x62f9b06a97c19b17cd,0xc2f9b2c2fab362f813,0xc2f5b1a2f82362f9b1,0xcd120fd0bb185e90d8,0x7de6b030fbcc1165d8,0x6187ce60bd2ef30c98,0x67c5de60c9187d841e,0x47e3fe6985de6b05de,0x662ef311f97613317e,0x662ef32c2ec1662ec3,0xed20c08b3ef31a2ec2,0x1e0c08b3ec6045a63]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 658 1999 [0xf403bb9ddcecbb2e37,0xb9c50dedeae6ab9ab0,0xcb999ceaee765d929b,0xaea4765ddddce8fe3f,0x8dcdca3ae0fe63f8fe,0x3f8febed5c905e1f73,0xb9770fb8beb9d5f4de,0x537cc7f1fbaed4de63,0x71475ddddc6e6f9aba,0xeba11c11d8fe3f7304,0x9ba474a361f0fdb95c,0x1e88747f1f95d755da,0xc58fd239ddc1f0ffd6,0x3ee77770f95d73b231,0x6f9086ec1f0fdbdb94,0x3f1f8437abae08ee4a,0xf87f2ccd1d6f6ee754,0xab92b24d87a41c6db0,0x3ee49e87a61820be3f,0x7f1f84f4dcde3ed71c,0x28e09ebbbbbb213dcc,0x3bdf423827b1fc7ee6,0x98ee49e945e1178bc2,0x97d71cf48371f31c3f,0xb9d92ad87a823c7f1f,0xc58fc23adeae673bbb,0xd0fb9c905e5f5cecb9,0x1d6eeeee51f84f5c53,0xd87aa1c79b8f1f2ccd,0x77b7228feae5aeae2e,0xe0fb83e3183d60c71b,0x68fead1fc7ee8ee8e,0x3a387dce0fd588a03c,0x477668fe3f08d1fc77,0xc36608e28c9d3e538,0xcae48c31dc30d9a3c7,0x3739b2186cc186cd54,0x9491d5a09e2b2c0fe4,0x6edbb3955f3356aae2,0x36ee3b993a74d3aaa7,0xd704f4ae29ebc7169b,0xabb29d8a9caef56717,0xa9a65a6edbbab274f9,0x528c63e3d34e8a46a3,0x91d5a884a09188ec62,0x9510959f78b1aa6d54,0xd5639183d7031d39e1,0x1a0f60269c635a2912,0x22f183da0c11dd6a35,0x3e3cb18f8f4d3599a3,0x1ed86099a69962b2b6,0x267109ee534c27b71c,0xb54cbeac527a5cf31c,0x129ebc74534cbec427,0xc60f7030402644427b,0xb269c63c63d5456868,0x71e3108995821bd93a,0xec5a72d95ccd54c232,0xc371a772db9cc12b2e,0x62d65dd]) (by decide+kernel)
def stopd7_23:=stops 40 [0x418c08b3e42f422cbb,0x1760822cbb0c1165d8,0x8b345d8408b2ec22d6,0x2f4e1ee106302f4fd0,0x5e96e4f23fa9d8fe30,0x82f4b70bd0d52dc30,0x45f840bd2fc2f4e16e,0x207f97e203fcbf0bd3,0xcbf0c1fe5787fa62fd,0x40ff2bc3fce17f583f,0xc52f44cc7d182665e8,0x97185e84186187e8c3,0x2f8674617a12e30b50,0xee1223f8c0912fc674,0x185f880430f7101861,0x185fea185f94185794,0x20d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 620 2032 [0x3043729efbc123bc37,0x58a1f4e9fd5f7c5f46,0xd9ab59f7b34d5aa9b9,0xe7e5f4b4b3d0f745c8,0x63c4f71884f04f739f,0x2fbe49e932d39e97de,0x7a13c53d786fecff3f,0xcac328ac1ef0991f8a,0x3ad9fd5b3fcffd1fd1,0xf9fd324acfe3fbd1de,0xb83895a3e7d1e3b367,0xc3089a8c520bfce7ad,0x60f80304027064a920,0x65b354c62451318d0c,0xac1f0860f22cb38d57,0x2092f2fbe19ee4bafa,0xd33d08422423aa2f66,0xa56b58c7165e4becfb,0x7c608bccf9383e2118,0x4011d6c5f8bde0fc58,0xe4eeef968c7318e30f,0x21908eb6423a1e886a,0x54cc1e9817b4638c3d,0xa8331f358e75acf4ad,0x244cd16c9334639087,0x5b863ae241b087aa3,0xb3659832b061183d60,0x6dca3478e9d3d6debe,0xcdd331d6d38469cdb5,0xd3d56dc823126fde62,0xf9044b7cb357f7b349,0x7e66c943ad04f1cb70,0xed26dceaa18e287ce0,0x1adb21f280c30949ea,0xd39ec97cd3d382f2c7,0xde9b75b728613d66f7,0x4e8db4f472dc3e60b2,0x6bdecd64278e7a71ba,0x3e71526628184f4a1d,0x8d8470c0e3c7094918,0x44e9a6e0fa015cfdba,0x9b54e4db8e3eed94f0,0x6fd94e9953ed6ebe78,0x9be4e9d46ca6ece755,0x38e78a9847416dd978,0x95c1f4838ecb3166ca,0x397c9a74fbdbaf9e36,0x21f5086d87d9f67c9d,0xb789e26976e86bf7a,0x5d51d30afde8a5709b,0x4e707d6083e8109b0e,0xd2edd57b6cd371f1ed,0x5bb0d84727e2d933c4,0xfc94f044e9a6ec95d0,0x953e6be791b54f98f8,0xf1c67a311b0f92b4e9,0x573c8d6aa73adb6e8]) (by decide+kernel)
def stopd7_24:=stops 40 [0xf185f9088c27c8347f,0xa5fbdf8fe11e309f08,0x4186fbe1898fb1836,0x85b8c28c2de90c2fd2,0xff0617e3027cbe0cb1,0x23f8c4c68df083131b,0x7f0c30e1ee30517e51,0x2ec90c2ec60e2f9f04,0xbe48e3f8c2472fc622,0x4617e18630bfac1061,0x1870d1be1061c37c20,0x830d38fd0f90830fd,0xa2fc20c817e10738bd,0xfc312497e49a3f8418,0xe18b70830418f72491,0x1060871fc12]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 500 1983 [0xa9cef79250cf55d51d,0xe625a93ce7061d5dcb,0x1206810fae0241d6ab,0x808ecb9d43f40a6195,0xe0a9e2b87e815440d,0x5af78236c74b4e0944,0x9440e82f78e557d1e,0xc7da150fd478fb2236,0xc46c436abd469b6ea3,0xed1ffc0ca8fa6d1f6,0x84747dc1908e34db13,0x57cc3b4e514f047061,0x84747dd11c207e83ad,0x613d39473c3f588d63,0xd3695d6f6e11c53c18,0xbbdfdc7ee0113a69bb,0x9a6c63880011c699ba,0x477d368fbc234e9953,0xe93488cb64d495ba88,0xac123afed66182f24f,0x80c8f518f1c80c05f6,0x9ec4c44c418613d207,0x78fe407ec1e8b47df1,0xf00094880116f1fe06,0x6f1fd4103c3d1f41a3,0xaac73c71aae37c8021,0xe945e1178beaef2467,0xa3f98f71e38fda3319,0xc75bf6f8cf57e6b927,0x4be2c567a570fc223a,0xfd5c5f534cbe84704f,0x17cd3d08e8fc423d40,0xabbce0f2e7143ac7ad,0x7103e198803073c503,0xd287ef196c23bd068c,0xb7a3e7347e4012f79e,0x93100819f200c33ecf,0x844989bd1f35a3f280,0x98d22f79880516f1fe,0x302d796d277c9dff7,0x1056297e53482004c4,0x40e3bc96916b6c9882,0x9013354882305f104,0x60e5904a293b1790d2,0x3346167904c3c76c72,0xb3152928638247285e,0xfafc74bc5694bc54e7,0xc4138595e23488b66c,0x4e0b97cbc8221e1b7,0x8c1650bc268c220a01,0xca9694414829eac720,0x540ddce8844904c030,0x2590]) (by decide+kernel)
def stopd7_25:=stops 40 [0xb2fc20dc17e10638be,0xec674117e4963f8224,0x184b9661025cbf1031,0x4b92696e12ea825988,0x17e10c4cb70812e5b8,0x664e3f193c82f820dd,0x86cbf5431fc86df17,0x5b880bb2dc2ee217a1,0xb73cd1fc7d47f0bb94,0x765f85d86a96e17618,0xc36c417e1b710bd081,0x20fd0db385f86da62f,0x1efd2417c5be3f8689,0xf2920af2920bf101a4,0x8f905f9e48fe79320b,0x11f209f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 571 1025 [0xf8bc5ee71058082b19,0x105a03570eba0e38b6,0xe94b3105c082b2fae7,0xce20a839c50d241782,0x6019882e050378e0f,0xc4140f7830caec8c71,0x70662e93e482d041fb,0xf8ecd47712c82f0c41,0x2804890521a7880d15,0x623349a641889911d,0x1d9a8ef17e2e2cc5d1,0x9e20c81cf101c2bf,0x3e3a934c833133c3a5,0xc8c2ad3cf101e363a9,0x27863ab1c82305942,0x1241300c32a4651064,0x28833018630b230bc1,0x481c83a9061f8bf161,0xcb113107520c379592,0x7e71c3f304e10de1cb,0x6888ecae08afd3845,0x680a7c70fcc1df1c2,0xcb1acbd2355dc7a699,0x881a23ddc625a2c430,0x1883503235a68e688e,0xc41a80951103811068,0xb06608e104055cc13c,0x707ef1070088837041,0x6cc11c2088f7883915,0xc7883a054fc52fdeaa,0x41f020f417c41e020e,0xaa65f4a9844a437aa6,0x5629e882418207c6a9,0x4431241d88d4688360,0x512898c6aad5da5b9e,0x50f2a483c041b8afa4,0xf7aae20e024f44130c,0xaa4a3a2112187ef046,0x222c414112a4be08de,0x2b420a8a930422fc51,0x20b0220fc143ab106c,0x22cc4200890762354c,0x8210c04a2108131082,0xc021103106019a220b,0x106c1880b0efbbe20,0x34063841904422820e,0xc54fc3132a72a6e708,0x7844d988401e211857,0xa641c8f2673c313843,0x657083613a720fc471,0x3b04238a8a69a74e9a,0xef45bc420e02118448,0x1549908023e3d883d1,0x10dee1074108360841,0xf1e9907c3c99cf0c4e,0x6995c42484e9c84811,0xdc7550fce229a69d3a,0x1cef7fdf0943f3878e,0xc3f40f7fdf1fa01094,0x169c32884b0b1]) (by decide+kernel)
def stopd7_26:=stops 40 [0x6907d8dac82fdf0c7f,0x6ffc905f84fc82f9f2,0x71520bf2e11fc22690,0x3a417cf8a3f863920f,0x6417e8a41764a4176,0xa5ba718fe10e4837c2,0x974d17e10974bf044b,0xcaf153585f821532fc,0xd1511fc544317e1054,0x28bf2110bf0c15b10f,0x81441c7f020d10f788,0xd2f41440fd3f620e2f,0x7eda885fc4705fc40f,0xe23a2fe2502f4244a0,0x151c7f4e51ff7442f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 377 2124 [0xf78e524f3447731e1f,0x1c69a470437d643e1f,0x93a729bc41e09d3dd7,0x5e20f862107855612,0x9eb571a894f44200c1,0xa56c42104ca1bcf225,0xd5f55ae38df1088061,0xae49efbcf3282f2f8a,0xed53682f2badfb7c27,0x3fefa9d39532fa9eb,0x6fb7b17c58e529a7a7,0x481988423135dbceb7,0x60c32a5e5084a06108,0x84484f57da87f8b19e,0x8362fcc2130f1c8e10,0x596c4c2138c917e6f7,0x819660db307ecd539c,0x609ec9483290650842,0xe10a82c2f54b221486,0x9ecfa656d67082b48,0xce10ac10d6cdb60c36,0xec42160cbbbb931789,0x9658d62168622662a4,0xc21738b2f3f1a21708,0x843c26ee3e9b971612,0xcd694b476442f0ec87,0xb0cadfab8ad6d5d1e3,0xd5f33147379c55bb94,0x5a49dddc42f04cd118,0x601eb4b86d2962b1b1,0x47584310d5b113108,0x86408aac9fa7e71dcb,0x8b97210cc1331792b0,0xc8e939fcd62c9165d,0x2864663a303d8e10d0,0x2b23]) (by decide+kernel)
def stopd7_27:=stops 40 [0x42fca54d17e10a54bf,0x42fea0e2faa0a2fe15,0x4a868ef089d25fa738,0xd0be05d0b67c7345f8,0x96a08394b7e868be09,0xe5345e840e52f41072,0xc842854972f8214b90,0x4296a10b30b94810a5,0xb085345e840852f430,0xf8f31019f1c665220b,0x3589105dea7c5d8804,0x1e7a82a4bb10082a4f,0x4d45da41008f348203,0x32e69082ed204107da,0x1ce20bb10196598809,0x80530f3101a61e6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 665 2139 [0x10c3aa8f5421a8c84a,0x3da87dbf10d85462d5,0x1b8099dbf6fd535f65,0x72f035110e05057542,0xf7a166fbc702221008,0x3fe3fcb26fb3ecaced,0xf473ecc7de4d39cdfa,0xe63fe3ff21138ff8ff,0x18a7f081e3fd34f258,0x732dab6b61c6870e22,0x34c38d750f1f47deca,0x4f29d38437c69d69fd,0xb53094fe9e4ba6588c,0x13d382fa7fa7faa6b7,0x19e0c319e8096004b0,0x7812f9ce4d349eadcd,0xc99b7de381111c0439,0xf663ef269a4f56f6fb,0x4f258d7d089fbefa39,0xd468e3089018207f53,0x6f64eac9a61c2ba878,0x464f31d32c46265608,0x4827b313e7c759aa99,0xd42afc73bf1da924f6,0xcd4cc449033e3aa558,0x6a824731f1e9a79791,0x55aaf967c75638a7c7,0xaca51d771d11284cf8,0xb42258d855ebc635a2,0x49a64550f4d58ca8e6,0xca5d34e29a6f1d24ea,0x7ac79126991269b424,0x89f934e3e3eb5358c3,0xacdfe7c37aa191f1f6,0x4beebecfabd7aab9e8,0x54c67b253c1f87fef6,0xff5ffbf75f07e1ffb2,0xbe4d3f44be8fa613da,0x3d638c6b1f5f1d7afe,0xc4f3514d3aa2b82555,0xa6ff048d6423a31ad2,0xf87f1cc621f87f18e4,0xb5febf4d3f1437d621,0x47973ac7c63aff5fd6,0x5d78c6b44db38e1134,0x5518e6b1f1fac72322,0xae3efa47089c231ce7,0x3844f054f232213d94,0x88a00a9e4be0914aca,0xa223c23ba8fc5eb34d,0xe3e258f28e32d8c708,0xa9d63c2b0911ae314a,0xc84f65a7c708a42a38,0x37114c54f749a7999e,0x2827ba4d3cecf65a7c,0x35a1aebc12861b88a8,0x94d5d5daa65f6427b,0x1154517dc6a8be3acb,0xa6fecfbd5e312d0c37,0x64a6f4acbe8c4be8ae,0xec9d7ef7cbec4561ef,43]) (by decide+kernel)
def stopd7_28:=stops 40 [0x5a7b841130fbd530bb,0x1413cc4069c7b880c1,0x3103dc4061673cc406,0xf7842031ee20816e20,0x45b880c28f7101837c,0xdc4021c7b6a0c5b881,0xcc4020fd3dc40214f3,0xecb7100911e6209023,0x804e0f7100881ee083,0x4045394045b88705b8,0x52fca342f8208047b9,0xfca12f97e16a3f940b,0xae2868af0850af2591,0xa17e95e5084caf28d0,0xcaf7c92857940b52bc,0xa7cb2fca12c95e5097,6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 888 2192 [0x10dc457118e7d1386f,0x8b023cab4ac2788930,0xa2de2f554445911cd0,0x2827b6f147ed116816,0x3c59613c44b0ad08b6,0x5f5f168898058912e,0x22e04d73226417d545,0x36031891340a9aaae6,0x5d4503644e0a117411,0x2874913c0b913a0db6,0x4387117807e50e44f8,0xe1c8a104500661b1f3,0xfcb2e88a3144510a0,0x914a03914802bfac3f,0xf6c45f01c3e7913c0b,0x3867f3e3469ba22981,0x6001c8a801cb2e3445,0x118446aa2932d9e6c4,0x16f2278186c89a075b,0x4625a22ac1154288a9,0x118801060267872278,0xedfe7e7b2ed8f5b5cf,0x8ae7e7ab020c010633,0x1118c6bf2840830041,0xbd7fe8e63e45602b82,0x35510afeb8ebfd7e65,0x115a2b1e4548229c46,0x42ddb0915e02122b8,0xc432ed8f9a45801194,0xc7b08563618e459022,0x3659645a822d07b22c,0x45b80916c33b5936cc,0x2848ba045c82848b80,0xf45bb6458822ec06df,0x78fe8917a3d1fc45e0,0x8cc8be1e8ed9b22c84,0x8e1198462d5bae6459,0x300448bf05f462b1b0,0xa64618ac48c2046082,0xd1086f54c8c504620a,0x41168027b4d3231817,0x37119c7bcd1b2fb22d,0x44640f118e3de56d94,0xf88cb046502f88c915,0x1e3842e1b091983df2,0x9c08cd118965c48c71,0x1db42234022d804091,0x231c118008bf1165db,0xe0318fbfef936cbb71,0x3c234866d916e03919,0x208c804608f46391a0,0xc4650469022946791a,0x3645c02e5c8cd11f7e,0x4c114a08c904610f59,0x8d615446a82e46a023,0x87f52e50e45282e5e8,0xf39da5cbb2cd8e9a1f,0x705cbe76b0fc3f4a43,0x102360048b9010fc8d,0x1d3420446a01f94222,0x3c1f87e73b63c7659b,0x887e1ffa3123281188,0x980fc3f2348119a03f,0x43f4d32364061d6246,0x78e048da01091741e0,0xc3c45e8655bef472df,0xdf11b83c46d8f117,0x24658f118a23ef2699,0x3f237411a40227e8fa,0x1c0134c8df05891bc0,0x387f4695b6235864d9,0xc6048d904708891ae0,0xc8e205091b00e0764b,0x47288f23904791c623,0x4ea21c46c01c8e211e,0x8711b46bf081e3e3d3,0x8e7151239846a98983,0xc534e3e3d34ca1cb2c,0x6f11b817238c070e1f,0xbc8e819f1e133e3cde,0x3f3c3c7c4247d73d24,0x182390074c24788de2,0x73edaca363868c0e22,0x11d6288ea11aa23a42,0xc7953081c8d9150f1f,0x91d813a7086f2c7861,0x4c21723b4174cb1189,0xa6c9b4de6f23945507,0x7ec8ef0e711dc138fa,0x9023c411e00a07dbb7,0x49ae746ed7388f3047,0x47a88f8f23d04bea16,0xf658f186f31b77f6dc,0x7b0a848da0502efdbb,0x23e44791f023c8f704,0x9e8c4a4bc8f412f08e,0xa9fe36525e9a7f9b4,0x4bc8fa0e8f08ef11b6,0x658fe7f9f8f39e8c42,0x592f23d447b88fb09a,0xc8f7047b0081fc46e0,0xf813fe6d916c6cd0e1,0x1f11fc2a247e88d511,0x34cb1e9a61c8df150f,0x7842fc8ff06f37963d,0xaa7e4fdeacbc900159,0x38f085ff3e9f3e9a71,0x109d38437a69c7c795,0xe991da0ba6588c4c90,0x4d9069bcde47c04d30,0x7920433e3c267a71f5,0x7c88fcf0e58f2e7a49,0x80a658fcf2380565e4,0x23c7afa2481]) (by decide+kernel)
def stopd7_29:=stops 40 [0xe68ffa82d4bf25a8bb,0x22817e47a3f84d45fb,0x708202bcfbb81041f6,0x6cbf0816a5f841040f,0xb7102125f88d8fe104,0xc7f1351fdf3c7f11b8,0xfc3a47e08f0e92f93b,0x2ec23cf2cbf08f5492,0x9a97e11e1525da408f,0x8f38fe11e3ce5f8478,0x41f611e68bf0811e5f,0xe62a10bfa5a0bb4813,0x9a0fb0826a5f98a8f,0xf9e99a2fc2683477dc,0x73ab1fc12c596e7a63,0x859cb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 520 1137 [0xf78b122b02476463b,0x39089920a0a9a52482,0x2086f4d38f8f24107a,0x84d7e1c3a652e11362,0x81ca9975ffa31fca69,0x301980070e23a8d7f0,0x1581d43c6a354c4c38,0x190120e231624187bd,0xb11d2098708023b022,0x222484021d408ee0df,0x3892142a3e47508921,0xc788e71e242c508f02,0x8921609081423c823a,0x23d0243007fc1a46b8,0xd38f4d3239c121223e,0xe987243008f61830e1,0x90c0103d4634c44d50,0xf835fea1c26bf9532c,0xaebf8e12066201c388,0xca090d014d30e4708,0xec04c9921c2316a891,0xc86605cb921e0a5d88,0x6138e38504c3f0fd34,0xf87e5974488008990d,0xfa69943f4c91109a61,0xdaff5f8c2f54c8ed01,0xebfd7e54e29a7549a6,0x6935fa7aff5fd4ba69,0xa0b19226091201232a,0x122a025312280a508f,0x1f80c8cb448b0a87ad,0x922e3dce06303bca1,0x1a0e24641230047f05,0x2362bee4258206c389,0xdfdc91b119238027b9,0x212478471923a0607,0x1150d7dc9200e7123e,0x491824884718900092,0x1283881a1576a139ee,0x1192480e04a7b8c372,0x892321dc926018c925,0x3829891a157478f5a,0xb511c2408246c7bd1,0x5ccb458848cbef924e,0xc92801ad56232891c0,0x4a8925228482048e88,0xc238e31c623f824580,0x200464950a24585123,0x172ed28916152f11d1,0x5468483049202a24ac,0x2494471fbfef925606,0x5158c927091d42420a,0x471c448615f7de3848,0x25808650c0fb1d121c,0x92b15448a8a6212201,0xf7eaa3424482454468,0xa49788c92e11c64968,0xf123185cb2fdff7e23,0xa997d2babed45feffb,0xfec773ff3fd5dc4b1e,0x250ca3b9ff9feb1af3,0x562113537d5]) (by decide+kernel)
def stopd7_30:=stops 40 [0x65a3f023412ddf447f,0x6ccbf0c3665baa58fe,0x798fe9e23fbe98fa10,0x612fc313096efaa3fa,0x853869479ca145f842,0x47b90945b869417279,0x28516e1a50a3de1069,0x822de50e2f8f96516f,0x4814a3cc14a1c7b065,0x28f794e0b7052911e6,0x49470f7081945b8405,0x97e74a10bf089ea5f8,0x10947b844f92fc227b,0xff74a2dc24a1153dc2,0xf3ec8fe087bcb77d71,0x2e236a5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 429 2352 [0xea9f044bcf67da427b,0x765f044c4a989cf4be,0x4a69e467cf8e123844,0x8c8cc97847624704bb,0xc5971f18e4e4a92f3f,0x64333123c243fc312c,0xee24800aebcff18f8d,0x809ed207f3e1b84688,0x8ed607b0dc4920048,0x9ec3758197e3849409,0x4b0e7ff754f9ff9fea,0x7f125c5635b7f786e2,0x789300b6ffde62a65e,0x2596254893212d1c5e,0x428e1b9624e37de8c7,0x24207d165870f54893,0xe8b3f6fea9a189126c,0x893a0b6fb7f51c49c1,0x26867e79658cf1615,0xb7f6fea04d012785bf,0xd181e94c4a98d52533,0x5250dedfb7ea9ae653,0x4b8a4f4a1f92c27b09,0xa87c430ca989449cf6,0xb7edf0891acb2c213d,0xa442b182f0d53ec247,0xbcbe89531aa6a6f4a4,0x54c4627dff7c2268a0,0xa939afa5cbc6259755,0x2df94cc2b89624f88f,0x971b7f9b7e5ac70940,0x5fa3ec592128447c15,0xa35ec894604a21cfed,0x7494d3129444b12907,0x2acbb7e75c44a60585,0x9434d3082f129c47c9,0xf09ee354d04494de54,0x7c5125f462525f90f0,0x3ef144861844b437aa,0x929e897149e8c0f895,0xda4979630c34a4be28,0x647c6123f3ef]) (by decide+kernel)
def stopd7_31:=stops 40 [0x547f3d51b52fc5c47e,0xfa1b5585f821b52fcf,0x31d6fb698bb7c13e98,0x26587d827c98fb0cf9,0x1883e3bc29c33e3adf,0xf0cf837cef8419f1de,0xe3f81067c73867c28e,0xc854117ef8717c09f0,0x27c5d9204f8fb2151f,0x3f9ebac2fc13e587b9,0x45f176222f961f67ae,0x7dd1f45a47d13d1f84,0xfdf7c7f32b1dccac7f,0x45f82b01527d823d92,0x238be0415238fe2f70,0x3f08fe082a511f615]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 444 2364 [0xbf9f7ef35f7c87c3f9,0x1f489b576a6e73dc62,0xef3557ca7b8c373c9a,0x7c7c7c5ab0faabfef3,0x87c584f14497c53da8,0x6bf7eea3f319613c35,0x525eeddd638c7dc238,0xf1f558f18eafbc63ee,0x1b848e7c11c18671d1,0xef0d751f9afb8e6aa2,0x8e6398d79fad47de88,0x3ef34db510f51cd663,0x1a8dbedf98d1a6d4eb,0x7dbedf1ac9a6d4d5f5,0x28527b25f790acd36e,0xdacbeae5f4d65f67de,0x4bf79f7ee314adabaa,0x3f21fed6b361bef258,0xbb7edff79d4374fa7c,0x597dfd7efda525f649,0xfb5ac3f7a26c37d1e5,0xf47f8a9ac7cbe692fa,0x5fa3fc35bbaf8a4784,0x9e592fabb4afde2e2,0x9d71f18c7c7a69f8b1,0xec391ae9b21e7deac7,0xf563ebe792f09ef31f,0x92fabb2ae830fc758c,0x8ee255c6232830eb15,0x477aabeef9f1c115f8,0x67cf8ed59df3e38234,0x46d36212a31f8e9c0f,0xcbbf3e3a50c226b149,0x98e254d63b1d381d4a,0x31963976ee8bac6aa3,0x615e79c438f8dd6d47,0x1f90fccdd6e730965e,0x2bb7edfcfdb4727d3e,0xecb2e3458e675a4a39,0x9a75a2a654cc746bf7,0]) (by decide+kernel)
def stopd7_32:=stops 40 [0xf2fc10cf96e1867cb7,0x10cbcaf0465e5f8419,0x582ed206b07d8ab8f6,0xc17e74e3f9d3862fe9,0xfe041ac1ef60517e42,0x2b07dd81c5f02b038,0x582fec382fc9582ec9,0x17f72c177702583eed,0x9f7493177bac17f61d,0x90517e90817e90305c,0xc647f0c6325f98b8fe,0x2bc98c316e901063dc,0x690717c9010e3fa906,0x408bf48e0bf480911f,0x92817e1098cbfa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 426 1192 [0xe0b39ef35efd965bca,0xde089a9bc22521b92b,0xb4ea312f3e8fa312a7,0x44c2474992c03dfb2c,0x62992c213a7086f2d2,0xe627b92c62a9325884,0x3544b20a875aaf8e7b,0x64b2825904693c9c0e,0xd12ca2212a311959ac,0xa75a4d3f8eb17d9181,0xb384f925984754eb49,0xa8d4635512c3c6a344,0x968110a69e495f19f9,0x64b482c25843efdd78,0x96b1925a87bf61cf3f,0x6c7bcf32580252d0dc,0x9125a43bcedfb7f325,0x34a7d1586f918ee8b0,0x18d654c96c1125a015,0xa9a53594978d5269c7,0x45896a3138ed269d64,0x972f125b4479a8c5ab,0x7097823caee9a3aaa9,0x4b7029625e88c6a19c,0xa24b804e25f025bc46,0x7e097211a25c411042,0x51c26004840f220c09,0x9f54113589658c7316,0xaacff8e13041631f1f,0x98606384c200538ccb,0x9287a49731e287188,0x27231f8c4b2ce384c4,0x624b7078e884486195,0x91aa892ca2b122141,0x19e7125cc463e310c3,0x98a2dfb7fd910c0974,0x2dbed1c1cfdfb25d40,0x2e7efda73cc9760333,0x31f7ec4c50597c4ba0,0x4bb08d24bb8221c7a,0xdc57aa8b22205444c6,0x47e3e263825cc17125,0x3858132004a89718d5,76]) (by decide+kernel)
def stopd7_33:=stops 40 [0x7d8ff48c5cbf48e8bf,0x97a0824cbd0c1265ea,0x429a5e8614d2f42049,0x1fc20c296e10534bd0,0xc206597e19618b7251,0x1761032cb70cb2512d,0x574c5d873822fc39d3,0xfc4d30fb09f4d30fa1,0x23f8e4862fc326987d,0x29e617614e1a61f639,0x34c3dc54c2fc84c2fc,0xfb1d30be043a61fc08,0xb8985f92985d920530,0xe98fef813e5f3a985f,0xf3f18fc13f90be0813,0x827cbe0c13e5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 573 1225 [0x97809f21cbcd463551,0x4b47c7bc71658c7d44,0xc8c28944e521edef14,0xf23de194445009e88e,0xf12f63c5225e806192,0xf1d92b897d04be008e,0x44bc80c3f7888b013c,0xbc197c4bd8f7897e04,0x8979012888c070b230,0x232320ea4187e25fc7,0x4f498001865f4bf2b,0x3b4f4bec98111c27bf,0x197df14f4e7898211d,0x87e8fe8f32b2323f06,0x18c0ef2b232360eac1,0x33c5acac8c8e83ad06,0xf1539f1895232888d0,0x8999e260c16b2b2323,0x23856621124c200c30,0x2b232389712e25c4b2,0x9194446819e260c16b,0xb2323f0449308030ca,0x61c4bf1612888e032,0x2618557c4c288e83ad,0x4650c25646464c38a,0x3545911e2898919262,0x2c3b7653de2593142a,0x86010de4c60aa48e26,0xa1bc98b09a7ef9ac49,0x2898c0ef31a47130a0,0xd04b208c2b261c130c,0x59f2b2323ad57f4498,0x4a5bbc4c70aacf8c4b,0xd5153260c04f0c7556,0x97211c979031319458,0x8932013e498f11961c,0x260012f4097104488a,0x4bd8224866344c20cf,0xa26442798964c708e,0x7b26484658738e4be,0x6e4be829be610fb225,0x341efd84213d93020a,0x99319cf32620253ec9,0x241d9718c775be50dc,0xe09126087bc91c5f13,0xc624c484a4a9926a3d,0xf08a53453c4c8808ec,0x5118d64c504a4bfa4b,0x2c3c725fc161c3c489,0xc7f1d501280457f351,0xaaf94793280b12abf1,0xc7ef113a8132815f8c,0x5771cc77ba71c731d1,0x9951570094004a11c6,0x55f77cf8e57e63b57c,0x8c71dc709e215f299d,0x44aaf932e134c99611,0x13c817308426712660,0x1932c0227ee4cc878e,0x8a6589330231266847]) (by decide+kernel)
def stopd7_34:=stops 40 [0xa2f8204f97c13eb0be,0xfc113296e7b63f84f9,0x898ef265345f842652,0x7ff87b65ffcc85f04f,0x2fc17c2fc37c2bdf94,0xf933862fc27c2bfe2c,0xee98517e41317e4ce3,0x1c5f024c38fe041931,0x2fd3382fc126447da6,0x7702263ed3502fed26,0x317e99d17e1130579f,0xd862532ef7262fc425,0x1c97e75218bf0c5065,0x82b4bf1290ad2f431,0xfc30569c3dc2b4517f,0x421292]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 465 2459 [0x27988c731c69c5378e,0x57dab77ef1c71894de,0x1fca7801aafabe27a0,0xafa69c7316ae31c43e,0xc422794e9c21be34ea,0xf57d5f4d308afa798,0x2e31a0c30892c4a7b5,0x588421121235f6a1f1,0x518871f4684f511296,0x44ea0577dd604f02e3,0x32c7e79e564bc63b8c,0xccab8fcc7e5d955f8e,0x1f1e91d90f0f099975,0x7882af3aa4bcfe512d,0xcc4f211cd7291f71c2,0x5d1d7518965d47d673,0x278044f319af55063,0x31a04f0027809e81ab,0x615597ae35e291df98,0x2300cccb168e96c4f,0xb88118008c0b1c0460,0xc3a091cc621008c07d,0x31cd694c6a25db0fa0,0x7d463551a8e5389ee3,0xcbb6113e05576f30de,0xb6e227c89ad312cb2a,0xf399612c21cf3087d6,0xc89f433c87fbfb86be,0x7b5b73bdfbbad2968e,0xb8cb09e32d87c6dfae,0x365e31c627d08d544a,0xfb155a7c94c4bb61cc,0x89f826b6622cd84744,0xcb1c684fd0d15d44df,0xd255b0f8fbcc27f07a,0x1cc6c128a36427f86a,0x98cb2f45cbc4a361f5,0x70c628e1400314cea3,0x226471089ca69844a4,0x5021e089c97989e8a0,0xf944b2f3c30ca5b364,0xd5229628188915bfdb,0x28fe2cb1ad9b2123d5,0xde6cf889b275a62820,0x88a0c325a56d58a0a3,0x20c32c722637cbe]) (by decide+kernel)
def stopd7_35:=stops 40 [0x62fcb94317e25228bf,0xf8538bf1a19c5e86c8,0x1b23f863938f71538b,0x14317e72716e0a716e,0xbf843425f864fd2fca,0x2872f430db97a34228,0x76193fcbf2e30c5f86,0x28bf842825f8538a09,0x853902fc30d497c282,0xbf0a70418f70a7145f,0x1a91f8317397e4aa18,0x90c5f92a8fe14e08b7,0x8b385c9764ae18bf2e,0xf97f082e4bf201725f,0x82e4f7141725f85c86,0x31d597e4f618bf041]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 503 1287 [0x937a03cc78f9622662,0xf1c09be0d989641865,0x25938009bf04191658,0x147137c0ac4dc88f1e,0x37e0367d9b25227043,0x2de4c4de226c9061b1,0x28f937cdf22700137a,0xc347866cb147737f25,0x420a3104219878b0c,0x8460e1cb8971a8d331,0x7d082f0c319ec63517,0x8857d22c71a407bee,0x30df2f178b1fde2c72,0x765df2ba384f061d62,0x704167de37fcefbbf5,0xfed98965e786194b22,0x376077d052e2cd6ff6,0x646165df2626e81131,0xc2054bca225804f147,0xcacbc77c1124e182c9,0x7c1124e282c9c4054b,0x5979e18652c898149e,0xab994bcc4b2f3d34e2,0x534e312718442793d6,0x89c7151c9c404e10ac,0x94cedf938a09c3194e,0x4d327204631c7b1c10,0xc471272844b4fe4e48,0x449cc09f21e4e40272,0x151897d10e1c9cd05d,0xe4e70cf24cc673c9c9,0xc721272813a009cf19,0x8e7c18c49ce144a308,0x5c49cf09d269964a38,0x1d93a003c961c3d506,0xeb127447cf8e094ff1,0x274467993a40b9d69f,0xe5893a602383f0fe31,0xd53084b12750153287,0xd7e9a6913ebfd7e31d,0x1e631aebfac6a9ebf,0xc02c1c39710c32c9d5,0x9d709a712fdec93a,0xc372718468bc62593b,0x8c3f0fd32a49d91549,0x80d9fa893b62b24ed0,0x8a8d513b82218744eb,0x6008309a71a2964e6,0xee88e6a24ec0275401,0x39cd9af13bc33ef164,0xcbcf0c329644c82764,0xa5c6aadfedfeb312]) (by decide+kernel)
def stopd7_36:=stops 40 [0x4317a1a317c2ce28bf,0x72ef9062ec3322f434,0x4fc2205f8670578608,0x7b90144f90145fc220,0x5ec61f88462f831038,0x17ec87d20c8bd0d120,0x872ff90f7c88177c88,0xaf20e8b72010e5d900,0x484bd8418484fd20e0,0x308797b0830879fa18,0x31af081063de10a2fc,0xe2423ec20c70f78408,0x506f97f68315f08113,0xb86381be7b8a0df27c,0x830a35c106147]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 594 2503 [0x84840f2d2d68a4a239,0x34b27681396127a293,0x9e004ef8289fed9696,0xf18089278813c20b2c,0x93c80a9b9429401844,0x9486682ff14f49e505,0xd2b6964ed827301522,0x24f382c9e60313f9b2,0x9e8a5412103c9e8011,0x2975893d2134cb0916,0xc9ea113d14ac4c8cb1,0x9149c07a7c1124f582,0xd806165eb1d22bea92,0xb013be0de5cb27b413,0x4c9ee11c9e604f2014,0x2a1e593e009ef04f50,0x9f205124f8809e93c0,0x413c233c9f00593e60,0xac13d209e704f2814b,0xe2058c97f27b03bf27,0x44a52d18914b8243c9,0xe09e30137f37f27b40,0x9f005cbfa24f40f0a5,0x9f4013d14c4243ca1c,0x82c9f605964fa88f1c,0x286964fc82c9f804fb,0xf42a2f278813c20625,0xf00c4f840f27ec0793,0xed70d8f9a363975f27,0x961c396b9b63b46d49,0x1265b70dd86f0b754f,0xf0f2287d53e1cb0e1,0x4e548a64121e1e4fa0,0x4b048e93b53d1749cb,0xb08038028f1c9e505,0xf415229984878793ea,0x94000b27fc13fc0b27,0x279c165008089499a5,0x3f2d23b8a6819a7c77,0x6dbb75dbc0dd58b4fd,0xf60eeac9f969f84498,0x4a020593fa138a6a09,0x161007a0587a2d256c,0x384f4536090f0f27dc,0x5345010a964ff08f1d,0x48fc4765a4ad27a41,0xf811961e358fbbe7c7,0x965010a27fc50a6e09,0xd246c7e3e50102d246,0x243c3c9f901e1f1d43,0x892800478f413d14e0,0x24a1ec52ca0304f581,0x229880f4bbf48914e4,0x69134b2ca010323b55,0xe390a7409ed04f60a9,0xc105e50288f1ca0411,0x85b1c9dc09c4f453b0,0xf4a04018633dfadc74,0xc9f1029e06281404,0x50a7a1e1788a070503,0x148a0601864f70f79e,0x4029f02cb0fc5040f,0x7e1dfbbf2824140c0a,0x480c328281410238a,0x82fa2a004943ca0b05,0x594120627e36596503,0xc5028150416594180a,0x97e3b84688ee193e03,0xed43ab4702c4016223,0x90cbe941a2a1e90309,0xf54587182f0c224328,0x193de038c48619653d,0xf27cc141c0b2c5430,0x53edb4a4544090f484,0xdfcdfc3151407282c1,0x594122de5078151844,0xc2be8a8e12703ca090,0x144fa6ca5939]) (by decide+kernel)
def stopd7_37:=stops 40 [0xd2fcbbc517e28bb4bf,0x28ec4bf3af145f8a3a,0x45f8a3b32fc9f4517e,0xbf04289f0428bf27f1,0xbb0c38be14b09f14b0,0x820c38f60c88bb2418,0x63cc9062dc9020c7b,0x3041911ee483166481,0x92dc1067073820c88f,0xdc12c696ea9e3d8626,0x78fc7cab1e5f023452,0x41aa38f67e7045bac,0xe648354b32408354f3,0xfc0870f69fc0835511,0xfc0871ee9ec0871109,0xc717c13a08be043901,83]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 598 2576 [0xd26f3edf6fcfcd7cf2,0xddf1530310562a586c,0x700ad8854d1928f1f3,0xc54f15978ddbf3e22a,0xbf39f4b5b45501510a,0x2ba88aa23318ede7d,0xcfcf5b9b6ff3eb8aa4,0xddbeb8aa6339e537f,0xf2103cb9e5d73cbcf6,0x6ca273c67a2aa04943,0x1f92cb1554070e94b0,0x503d291558243ca908,0xecb097ef349e8a4e12,0xd695965916edf189f7,0x627a2ac04a40f08448,0x9712a4644eb4d32c24,0xefc4f455913232c4b8,0xaba12103fc11255fbf,0x26965e4bc9731b19e8,0x61189b7edf089aa7cd,0x9a2d8e4b8c455e035e,0xaf88f099a6bc631f8f,0x9a4d091f15b89671c2,0x123518924d8976dac7,0xc3ceb2ca00ac225d7e,0xd6252e3ed3d1580243,0xe631c8c49565969a65,0xac056111f9802b04,0xc4b747747292f091d2,0xf31e5db2ce36596398,0xfeb1f892cd8af6dac7,0x3565d46c5621ef44b0,0x3fde8fc7deb2f35ef,0x7fdf089a39e8ac6121,0xfbc948aba03d3e189f,0x4784b942d2b2dab59e,0x163fde8c6be48e1590,0xf9eab747046a8ecb1f,0xe0ae213d182fab5639,0x5f39c13daf830ea909,0xf4a12f8e24b109e942,0xef5290bc4fbcd2908c,0xa1189fa87de79fbf5c,0xd953e30dfd704f4e3a,0xe84354d53e7039fbcf,0x27a10a4350e2113109,0x8e0844e525706a9084,0xcf42b48ccd298c5290,0x8247e2671fa9108989,0xa421bc625f563e13e3,0xeebc6587389cf7dfba,0xbd7f6e73cc25fb5fdb,0x4943ceb095212979a8,0xf87f4970960420084,0x9ca6ba7253d287d70f,0x13e50e9f4f8c0f611a,0x43f294943c387ca521,0x273ecb2f398cf4ae49,0x52d876b8a]) (by decide+kernel)
def stopd7_38:=stops 40 [0xe2f83f4717c67238be,0x20438fe3e91c5f1f38,0xe2e89021c7d121c5f1,0xf488717c0910e3f890,0x6638be4438ba048871,0x8be1cb0be043961ec3,0xf560438f67038be203,0x297c0871a3f82021c7,0x1cab65f2ac8e2f872a,0xe2f870f697cfd238be,0xabe38be1c4425f2ae8,0x8e2f87202f871ee97c,0xd17c10717c13a3f04e,0xd823df2ec10d397c38,0xf2ecce453cbd04aa25,0x14f445d9214]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 822 1885 [0xf6fb4f7251cd3d182f,0x93df79e613d182f0db,0x4590215404f436fdbe,0x51c8cc67aee1e1e58e,0x84a53e9f08928e815c,0x73afa3c381e181651d,0xf7ef328927f27f29e9,0x87d9645982ca3c05bb,0xf7bff7ec3f3cca2c05,0x24a98b8e28c43d6d7b,0xe02664c90cc96919a5,0xbf6f8734a4a3d19943,0xfe51e069e87879730d,0x5947c2a922cc661124,0xa2f057bf28b01c1796,0xbfcf328c807a52f534,0x423877611e3e4b7bf7,0x2a4a200584747704f,0x334a4a3f1997996515,0x4125208cc992199480,0x2ca3c05961cf34948,0x3fde7993f93f9645a,0x1e1b94661ea687945a,0x1f79e652184a7d9268,0x25742535f645a8286e,0xf0f2fb26c07b25d07b,0x22d03dfbdf94781290,0x93f96594880a9f733d,0xa5a5180482f28b413f,0xfe4ffefd946803d297,0xb29147bf645a8186e4,0x471ec9741eca46094f,0xd97ec224de39ba4f4a,0x94f4bed25248494903,0x8545f5f7d944bdfbdf,0x5e1089284a9094b292,0x78462421289f79e690,0x525809ec5ad4879078,0x52682f32cb2930478e,0x406248b705949c0bf6,0xe1f587f089f2874143,0x25139e7eebe946a121,0xa4f054917023c72a7c,0x84a50051b07a1a10a4,0x2910147c0212944063,0x14a8025298084a5201,0x14821e76916df2954,0x2c252784f84a9f292,0x94920a42056fdbe52b,0xdbf6fa4f7de798417,0x60bc85605f4dcdea2f,0xc829603c7078794ae0,0x1296807a7d3e1e1e52,0x2d87382128ea8bc3c2,0x20bedfb7c22f4a5c5,0xb8c17b85e42f1794b8,0xf71e394ba3319e9b9,0x1486f9e6e08527a52f,0x94c0129f652f8f7ec2,0x61013d879b9b87de79,0xb98793620a1b94c40a,0x20199841794c603c3c,0xef7ec3c3efd87a5253,0xcf30e7efd94ca12968,0x2d42ae299c14cc330f,0xc3c3ca6805f6505f99,0x2fcc210f29a4252f0d,0xa9a87d7d944fbcf328,0x97ef3cfdc7738be84,0x14ae3d0dbf6f84a1e1,0x5330298c14c23d2970,0xa7c3ea9f2c3fa4a680,0x42a2f87f87f2e5de06,0x99c0794c42a2f4f94d,0x870e54fbc0d4f9c0f2,0x43d3e303fde6305faf,0x5f1dbf4c56fa535808,0xe9215c7a4158afa90,0x3e1e536829b0078787,0x364099304ba825ac55,0xbc0d4f87487aa42079,0x8786a9f29b8175f4f,0x3a7d3eefb53e53500f,0x84b0979fbccdcde3ba,0xa03a84dbf54fdbf6f,0x97ef3cfdc773a394de,0xd3f6fdbe113f6f9610,0x6e49e943c21e1f5727,0x8bb0594e20b3729c01,0x84ccb2ca72054b8e24,0x32fab149e943ca3705,0x4f7574534ca98844d5,0xf153ea9e943ca3805b,0x238be2a4a730b3d2cb,0x113ef14f4a1e53802c,0x3d29c41650dcae4a7c,0x17cf]) (by decide+kernel)
def stopd7_39:=stops 40 [0xcf9c3f4bdac0853cf7,0xf4f7441fa5d920fd2e,0x2a997609facbeac083,0xbe04aae57825552ec1,0x1223ec91f497609584,0xc17e48817e49117648,0x8bf08d1fc234117e49,0xd92585d9204b0f3084,0x47c67992705d92205,0x9046823eeb12047992,0xfb084811f64b5023ec,0x848bb2411a5d920468,0x117620a08bf2468bb0,0xe41117e0912c3dc6cd,0x11f61960911e6e1117,0x61e611e0911f620a09,0x489]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 599 2674 [0x1ca7511ca741ef4721,0xf4a6f16fbccc71398f,0xdce09e84704f4ae682,0xa53cd3d386fefae8f1,0x84211c53b02c72f8a7,0xa9f14484f55c93d287,0x3d287ba6cb099965f8,0x4534ca9894484f5629,0x4f55c54943dcb65847,0x5d5c54965f8a9f144b,0x4b09eab862560bdc36,0x4f4a1e1084f65965f1,0x8a9f1448cf14ee0bf2,0x8acf4a771e099965f,0xdbb799714a6211253c,0x4f8b2d3e6cc372fde4,0x8bc3716002ccca7909,0xd1aa29e84532c69371,0x29f027160414f61dd7,0x62b900f45b64d8fa3e,0x2e96c5a58f97d18fbf,0x1608366dda4a7d145b,0xf447d563ed834a7a11,0xb0823c23ba0d97129,0xfaa0e92283b4647e47,0x6a83c7d1f0b0a138f8,0x9d526f37952588c17c,0x12a6354d53682f8952,0x94fc03c3dd943e2113,0x88f1d384f458609a87,0xd86ca9a2a000c8e53f,0x48049654082a5b26,0xd1f8fa4f4201200573,0x800240163f12cb2c7f,0x1299ed952d8b467a04,0x2f4950812541849504,0xd526f37a5258a7cd18,0x40470b0e1ab79c4a98,0xc4a8205408f7a312a1,0xca88118950e2254308,0xa1e2c7c5880d1b7654,0x736d834b8950623ca7,0x93604a84d32f99b6ee,0x12a1047e258fd0b121,0xe11dd316ca6f2a2417,0x4647cc6e3f23858c11,0xc7c7adcd091e9a6b7b,0x1f8f8b1a23e1009509,0xb1f8fc4b8969e3a78f,0xd29d63e54ca8a115bd,0x844cb8c63c74e9c21b,0x38306e38fc7ea9948f,0x51aa2cb6b5b453c816,0xca7b29e047d12ca8b1,0x110a53e69e951803c3,0x51c232c3c7a712ca8d,0xab6c6a345478a163c1,0x8ae80a8b094972c7e9,0xed3e697e6a9b518c71,0xf2a7d53d287ae6cb29,0x5adc6d6b4a791ef7fd,0x1f165480a8d5162c80,0xb1a597c54880f58dc7,0xf044a69f8a9a282f6]) (by decide+kernel)
def stopd7_40:=stops 40 [0x7088bb2088bb44b0bb,0x3ec202447dd60488f3,0xc88d1761111760911a,0x225b821a32dc119697,0x8bd0518beb408b7042,0x77c8117609917a1a20,0x81103dc13a2dc10439,0xf0404e0efac09c1ef5,0xf3cbf705f65fb8405,0x32d4108996e11c15ee,0x8264b70443a5b8211,0x808f70c3045b84c8ee,0x31045f8404e8f70cd0,0xcb93331132e4ccc7b3,0x6365e841132f444d58,0x10874bf08]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 669 2706 [0xf8fe7c1125f144bc37,0xf0fc8787c750f729b1,0x62731e3d04f4591090,0x295a52e5b6294d786c,0xb3d0804b015d4012c1,0xa2d97dc629c94f6aa2,0xdfafecd7d9086e2c90,0x46a8b164c516e38f97,0x8b71a7effbf92fc95d,0xbf12e258ca16503c8e,0x971896f1daf7eb5eff,0x842133aaf7fdf295ef,0x89089f565d6293d287,0x18d7d182f8a6995310,0xb9f8b1c30ebed53afb,0x7ab38e1658516cb9e6,0xa094c6254f21aa6a2b,0x1844c4a7a2cb84940a,0x693d0f0faa7c250f28,0x35a5cd65f5679b2d0b,0xb2c238b2f254873897,0xf34f427aae2a4a1f49,0xf0f77482f2cbf1525,0xa16ca9166026a1f45b,0x12e6b4b9acbeacf365,0x92a53f4fc9c6a52cc3,0xbcf4a1f45b2c266597,0x8a6995258844d47c58,0xf4a1f41b2da7b8c7de,0x43c63517965f8a9f54,0x489166426a1e108449,0xfa31c2bf0b3406b087,0xb7ec72115d857cf3ad,0x36047057abc57715cf,0xf6d39297297d59f6ea,0x3e5c531051394e6bee,0xa4bc5392a5d26fbe95,0xd5374e935298cab38d,0x4700add16a5dbb1a,0xd8f1c62bc2011c057f,0xe0bd29c9792d716ba0,0x93daf830c67b9884f4,0xe0086cb6f0312c7286,0x4349ee7decfbc7022c,0x4fdf7d12cdf93b71f1,0xde8c4a1bd432c6be84,0xa7ef6798b3a2d375cf,0x40e6ebac63c7086312,0xce1b08b3c0365bb4da,0xb37e4cda76e3ef376f,0x31baf3ff3ff6b8956c,0xf9ff9f463ecfbd9a86,0x9b5f1c08b3e220739f,0xff9ffea87ecffcffc0,0x6fe50dc6c350c2279,0x3130da96e3c70845a0,0x758f566fe41b37ff7a,0x1c39735870e2d08a8,0xa1bb6d97f15872c5a2,0xb747046a8ee350cbb6,0xc11aa6756ac5ebf9ea,0x7c755ab16afe7aad71,0x3d5abe5aebf1c1192,0x750f1f47c7185a40c1,0x1c650b4a1e130756a8,0x2d30a8fa241d4830ea,0x7a2]) (by decide+kernel)
def stopd7_41:=stops 40 [0x32fc30d404bfad40bf,0x8897e34670b70c350,0x7e26b585f92dac2fad,0x7e10444bf26b1fc96c,0xa125fda5072fed18e9,0x97e109a4bfb470b7b4,0x817e102a1a5f840a85,0xb9ca05f840812bc204,0x49c2fce3a2dc21c747,0x7610664bf082765f08,0x4065f843b52ec20cc9,0x84a97a1f210254fd08,0x2542dcbfb812a5f87c,0xc254454bf0cd0952fc,0x5f87c902fc204a9a3b,0x10d1de1143cbf0f974,0x228897e1f2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 414 2738 [0x45a804c2d3828c5b31,0x633cc2d48267e2d5f4,0xfaf9df77e31abbf570,0x52522d880f90c377dd,0x1e9996e29bc72731f5,0x14d32b85b21188d71f,0xc80571e61ba8f8f0e3,0xc27cf8e16d44476116,0xb511eee3d34f358996,0x8f0c3a191992f08ec5,0xdb021ae3f3132dc625,0x685b70c15c7d1f7a22,0xe1d294d316e055534a,0x86103a522dc84aebda,0x6f9be1c38b741df943,0xf85bd11aaf0b780e26,0x2df08dbede5f472162,0xeffd1cf85bf190fbcc,0xcc2343fbd50e59777e,0x2d962dbf21c39cb797,0xb2c38737c5c004537e,0x95337cdf287c8b8206,0xe2e1077e1cb2ddfd43,0xbf9f7a390b13113070,0x18c1eb06cb3fb3f911,0xc15846af1f31f2ee5d,0xc1009b15a8d4685c30,0xc63d54466603185c40,0x17142c8d93ab269c63,0x82b08d9f47f472b14a,0xb8e0b258b8c08bf79,0xad5f146293166c26d5,0x255511720457191648,0xa22e488ae3cbdac12b,0xc4c44d9f445ca0f586,0xbc892bf7a22e587ac2,0x3b10b983244b5a6d59,0xe01cb1734311331669,0xe0b2c5fbccc5d6485c,0x1a9b684a8b0b9]) (by decide+kernel)
def stopd7_42:=stops 40 [0x7a105be81fa1035cbf,0x5bd02fee502fc5be81,0x1de22b40bf0cda05f8,0x845132fc35c7f0940d,0xd1de2dee8bf202de5f,0x1373ec228a97e105bc,0x2026e5fdc1372eee04,0xf6104dcd1de26ee8bf,0x1d17f70817f70205b9,0x5f843b72dc228b97f7,0x8579f610814b70840a,0x2bcbf0b70af2ec205b,0x20579a3bdd05797e40,0x827a5f0413d0b73f8,0x4209c97a104e42dcfd,0xf082d25e841690b73f,0x97e13e05b9de11464b,0x805b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 398 1488 [0x116f289100e0007019,0x36588510c456482cad,0x2562927e9fd5d2b281,0x2b483ae930e363212a,0x4a3162b444724d4862,0x28eed94fd3f2b38136,0x2b1cac1238e380ad96,0xc88e2490611a8d10b0,0x16c1c3b64b2ac8335b,0xc592b4c1161d83872f,0x79f171895b25660a4e,0x88c76a3cad409a79f1,0x238f8f2b5815aa0b51,0x878870f456c0ac95ae,0x6fddf4efcc68ad905,0x5b623acd5135428ada,0xc3f89081512b7027c9,0x8fc7f21cbcd4635512,0x40c0f32b23232e31aa,0xc90a159a2b7404a2b7,0x6564647e2fc5c63e2,0x9456f0f17e2c251214,0x3560aec4ad41456f00,0x800c8cad6056f8acd1,0x945710f78ae115a2b,0x415c82b257188cb0f1,0x5878870f44858a2b9,0x70456f02b745668ae6,0x2398cae91195d00ae,0x5f2ba80bf8bfc7195c,0xd209cacb0afabe7a35,0x5760895d6231c5d74a,0x18ae7051a7557d34e2,0xb230aa39a2bb4515b4,0xde225770ad44ada072,0x7400248127524d3895,0x92057088e68af01545,0x63c63c6a3431b2c100,0x44b897ef6593ab269c,0x315e00aed057480278,0xb01e57108c56ba26a8,0x2c3d070f1e395dc0ae,0x257904f92bc4464d20,42]) (by decide+kernel)
def stopd7_43:=stops 40 [0x8be084231fc16ee8bf,0x344bd081a240fd091,0x8bf08c8bd084191fa1,0xd84e45d84e440fb09c,0x8f70810e5d842010e7,0x80a37c21070778420e,0x334816e19a1081ee10,0x3bc21dc97e1081a3bc,0x747b842072fc33421a,0x7468ef115745b84115,0x7ea36e8bf207745f84,0x72fc208a9a3bc228e9,0xb4424bf7ed345fee29,0x63ca68be29b1092fc9,0x345fbf79a2ed644d17,0xd47f5911ec7947e335,0x6e26d2fcc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 462 2796 [0x5ef0a036395de321fe,0xaf5057a02bcc0be008,0x7c82be015ee0395ec0,0x27cafa1afebe1c3965,0xcb71cfb71d3e9f15fc,0xb0e595e226b22d956c,0x82495f60227cafb01c,0x7e8f3515f805f10579,0x2f90184595fe0afe05,0x422c0054bc5f8b194,0xbe60af400380222c00,0x202c0c27e58102c040,0xc100701562cb05058,0x5e422b20d946d985f4,0x180462c1827e5a7e59,0x41e2f5c49b62fa862c,0xfc02fb02bd400f4235,0x20b08058388d16020a,0xf8bee23e1007a05961,0x66c4b8969e3a78f1f8,0x8e3e94eb1f2a6f5c60,0x850f1604285f8057b0,0xbf21e46596180b0b05,0x680945868f17e2c650,0xbf86d8717e8070f458,0x82bdc011c038717c03,0xdb2c28160e0b03057e,0xf00b2fe5961e0b0e10,0x6100b04057f017ec15,0x1658802c383bf2c2c1,0xe5dbf96222237117f0,0xa0aff06fe6fe57c80,0xf058900e58602c2416,0x6200b1401cb1305cb0,0x2c0015f60de1c3e79,0xe8a8fa36f2c3426583,0x150cfb3f12c487a22f,0x887f79ab8930bfc08b,0x365c4b11113a5acd9b,0x258a00e58b017fc258,0xa296efddfa52efc3c6,0xc08e30080f2c5c1d2d,0x3030102cb8a4b19058,0xadeaf8abe355e8f860,0x2cb2e5db8c6b116340,0x2c6c465f9bde0e9397,0x8963a024c12a2458e0,0x4efbbe518b163c3de,0xbb1f96361dab11406d,0xc7e11a3f8f1f963a23,0x8f18844cac10decd1f,0x1fde8ef1d66aa61193,0xe20d9b3fcfe992567f,0x11dc83bd5ac5963c3d,0x4763baefb63fc7708d,0xc7f1f84f5396c7f1f8,0x57e7c704688ef565ad,0xf4830ca26a31482fab,0x12c80461e58f858d94,0xb965972f55]) (by decide+kernel)
def stopd7_44:=stops 17 [0x71f9fc4d17e66e68be,0xb8314d1fdb8f84bf33,0xec5b771a3ec314d17d,0x45dee15b347d8b69a2,0xf8628fdb8314be15b3,0xb68f62dbb8bb16ddc5,0x1b856cbbdc2b65f8]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 250 2844 [0x63e231089e53a7086f,0x310d5f57d34c22be99,0x77cf8e08afc4765c6a,0xd5532e5e8b2111d55f,0x82c8c16440adfb7cb,0x16fc7b7cab8e5ca02,0x6f965cb965908b7cb2,0xa6f8a7d3f6fdbe113f,0x8c78e9d38437d16440,0xd1f8fd53291f089971,0x8b78e9646234fdff7f,0x4bd57bfef94af7cbf7,0x2c9416592049e87879,0x71306b4b2c9c165930,0x2a2fb7edf4a4ba7d3e,0x8c4f840f2ca4079650,0xd8e34f0178bedfb7cb,0x2e5d84db7edf49eff4,0x436dfb7daf6d53e597,0x40eea9f2f6fdbe112b,0x9584d3a2a659502cb2,0x87964a03c3dd943d25,0xa69c4a47e8b2a0d3d2,0x123f11da4b2c09a694,0x34eb1f891191f19f1c,0x634b2ca85164c230d,0xea1f06363f1f2ca817,0x5554f4a1e59380f0f8,0x3dff7d29f]) (by decide+kernel)
def stop_d_7:=(((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ (stopd7_3 ++ stopd7_4))) ++ ((stopd7_5 ++ (stopd7_6 ++ stopd7_7)) ++ (stopd7_8 ++ (stopd7_9 ++ stopd7_10)))) ++ (((stopd7_11 ++ stopd7_12) ++ (stopd7_13 ++ (stopd7_14 ++ stopd7_15))) ++ ((stopd7_16 ++ (stopd7_17 ++ stopd7_18)) ++ (stopd7_19 ++ (stopd7_20 ++ stopd7_21))))) ++ ((((stopd7_22 ++ stopd7_23) ++ (stopd7_24 ++ (stopd7_25 ++ stopd7_26))) ++ ((stopd7_27 ++ (stopd7_28 ++ stopd7_29)) ++ (stopd7_30 ++ (stopd7_31 ++ stopd7_32)))) ++ (((stopd7_33 ++ (stopd7_34 ++ stopd7_35)) ++ (stopd7_36 ++ (stopd7_37 ++ stopd7_38))) ++ ((stopd7_39 ++ (stopd7_40 ++ stopd7_41)) ++ (stopd7_42 ++ (stopd7_43 ++ stopd7_44))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 (LevelN_append stopl7_3 stopl7_4))) (LevelN_append (LevelN_append stopl7_5 (LevelN_append stopl7_6 stopl7_7)) (LevelN_append stopl7_8 (LevelN_append stopl7_9 stopl7_10)))) (LevelN_append (LevelN_append (LevelN_append stopl7_11 stopl7_12) (LevelN_append stopl7_13 (LevelN_append stopl7_14 stopl7_15))) (LevelN_append (LevelN_append stopl7_16 (LevelN_append stopl7_17 stopl7_18)) (LevelN_append stopl7_19 (LevelN_append stopl7_20 stopl7_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_22 stopl7_23) (LevelN_append stopl7_24 (LevelN_append stopl7_25 stopl7_26))) (LevelN_append (LevelN_append stopl7_27 (LevelN_append stopl7_28 stopl7_29)) (LevelN_append stopl7_30 (LevelN_append stopl7_31 stopl7_32)))) (LevelN_append (LevelN_append (LevelN_append stopl7_33 (LevelN_append stopl7_34 stopl7_35)) (LevelN_append stopl7_36 (LevelN_append stopl7_37 stopl7_38))) (LevelN_append (LevelN_append stopl7_39 (LevelN_append stopl7_40 stopl7_41)) (LevelN_append stopl7_42 (LevelN_append stopl7_43 stopl7_44))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:1777=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 188 188 1777 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=1777) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 39 [0x6797dd8017c006acbe,0x5f00d85f0015d2f800,0x4d97c00374be12500,0xbe161005f000a32f80,0xc01517c006fcbe01e8,0x892f80162f8294017,0xcbe3000be107005f00,0x7d00017c00f17c004f,0xe05f000eb2f83bc01,0x3005f0c005f2800570,0xbe0110be0120be08,0x28be01a0be1000bea8,0x30be4800beb000be01,0xbe0c00ae0098be01,4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 2023 188 [0x1115adea4cc44cd51d,0xb56ccc76acefcf8eb3,0xd1dc8cf8556cb67dcf,0x2094b2b2b290b250b2,0x564a592927842c8d84,0xe476a592765d9a966a,0x2c94b252eed94b2520,0x9766a59c959b8592fc,0x256c848f2d1da9649d,0x56c8464f2b0cb7c958,0x3664859a9559e7c772,0x8ed5b2d9f73ed5b312,0x5b2d64b41195909593,0xb9691e663b92d64b5e,0xe7de6b59acbcacd7e3,0xb1e527cf9f1dad66bd,0xa592964a5968412966,0x963cd476a592cf39e6,0xf9f1dc963cc7ee1230,0x3ce79ac798f2f23c9c,0xcb42c948391dac798f,0x979f1dcb42ccc77252,0x86a592f79f79a966b5,0x3aff4d78e36f6a4c92,0x6c23b9ae9cd74d4212,0xb210948a122eacb1aa,0xd2f6a4ab7213d08ee4,0x65b731e42469085d77,0xb72148729a92ed32da,0x9484302b0aa4d3724c,0xb76b40e4aa159f3e3b,0x4b250e4a14f0845bb4,0x54392a84d3684352c9,0xa6b3421ac650e4a1cb,0x90409c77250e4a1359,0xdb72550847735cb350,0x1ce3ceb18c37c966a4,0x8ed49f6e49e6d43928,0x948604e3691642479b,0xf1da86e47929642127,0xd4b241485210b259b9,0x796ae4592c93671feb,0xedd7acc721bcd7af1c,0x3fe3fe4cc6d70e4396,0x5fd7c892364d9b68ee,0x2c96463a51b2ade48b,0xe63cbaee4b35345b92,0x7a9b0dc9aedcc79091,0x71da9b8d441a8836bd,0x250b293e1756309937,0x7cf9a964b2523cd48f,0xab91648210b2592ce,0x5ed963f9279423fda7,0xf1c6d9a9367471ab9b,0x9c39aede78e3dade7a,0x84248da91b72eff5c3,0x963209b1c64c348a66,0x286dc46e83655dbccd,0xdcd49ab6d9bc7fc7f2,0x73e7cd5dff24592cd5,0x5dff39f3848f31e5d7,0xeff977fce7cf9abbfe,0xf08412964a412fc76a,0xf3e3b9597c24c1b524,0x4f8e842ae455ebd4b2,0xab1cac95b2d1b2560e,0xab659debbdab6427ca,0x9495989f1dc942cd42,0x85908412966b59695,0x73cd4b252c94b2524f,0xca66aa66a8ed4b259e,0x32aacefcf8eb355332,0x723b56cb67ee7ed5b3,0x4b252c8424f0859290,0xb596959b95959f1dc9,0xb115aa592765d9a966,0x910429aba56365b56c,0x718dafd7b26caa3610,0x2327846c958a59aab5,0xc462859b6b08d92b64,0x729ab659d4ead0437c,0x2860667c2ab65b2148,0xa7842c9340e4aa199f,0x8a456a964a59287250,0x8464f08d5a2b646365,0xb43650271dc95b256c,0x413dac608c608ec66c,0xed5b2d50e4a073aceb,0x964a590849e1099df8,0x4b392b2508333e3b92,0x2ac8da9648290a4216,0x6ae9bed223d9a445b7,0x8a7365c1b2251a4543,0xb2d926234db5693d3c,0x6b24c5962626ad6498,0x5b2c456cd7af59acd6,0x8da5e8474f968c6cb6,0x7ebeeb65fdb7777222,0x6c958256cd55ab8c6d,0x694d96aac9e1189365,0xd55b2518836562ed9c,0xdcfb56cb66b212bdac,0x7ca7aca7cf8556cb67,0x2164b2e767cf9a9652,0xc64f285928592c904,0x256095a8ad918d9629,0x2b238d085908c9e11b,0x2ad7777222e5a5ed5d,0x95ed66b371823b9f39,0x5b39f3fb56cb673e70,0x24f08592904bf1dab6,0x3650a33673e3b56c84,0x765d9a966253d6d095,0x65a50bff3e7c76a592,0xa429ad65a51435592d,0xcb638d0a68476b59a0,0x287212081c87210347,0xbaaded95d219b194ed,0x375909040e42c10379,0x1812d136e93375e7db,0x39e79acbba19cf845f,0x7f3cf8c0e46073cfd4,0xf3f9e7c21c943909ce,0xe42527a7840bbf1da,0x9394149f3e3b928725,0xbac75fe9ad669206b5,0x382f968a16f6b4c9cf,0x85271dcfbca73ef29,0x8474996c65d34218e3,0x425af6bda8bf1db09e,0x7f22fe52ee9d84a0d1,0xd45fc8bf90a4394841,0x9deb2b25a0d7e7cf8e,0xcd7bcfbcd6b212b2f2,0xd441b1c6933463b5a,0xf9cc46fbfbc71e79a0,0x7b6aea3cd771c75e3c,0xbacbf4dbaabbf37544,0x765a67754ce767cf11,0xd535754123c9b7479b,0x3597f32fb7fbbdde5d,0xe649b761779cf3cf9f,0xa5a392fd7192fe65f0,0xaaf5ac84a564256623,0x9f3e3b2fd564252784,0xf3e7cd6b359894a9b0,0xc792cc69835dd6b35e,0xfb7fbb675699dd7af1,0xc77e730bb0e69db772,0xcb69346c71a8ad38e9,0xb63375befef1c79e68,0x6dd5dfa9baab823a5e,0xff775431de11d25bab,0xcf39e6aefcbbeabaa6,0xafb5686ae6dabbf2ef,0xb5a9bb5406a90d555a,0x28c342f434a12bd0d4,0x34d769c0d405a8134,0x5a5134a66962d2eda6,0x73424936bd7249b926,0x16efb78dbfadfe6c24,0x6c305b0ca6ebd798dd,0xf95966d1b6a9b60db1,0x4df721c86bd7af5ca9,0xa4b5526ab4df5716af,0x26bd7ae594e9a94fda,0x969429489a10a6cd49,0x2fdbe9a8d365a7834f,0xcd4925bd2f5925937d,0x55790edf7d265a1094,0xd66bd7a4e06fde6dfb,0xe3b690d86c299ada6b,0x2946dad6dd3705baab,0x2509c57986d5f94fbf,0x9c842115e49b57936d,0x555f9578423fe]) (by decide+kernel)
def stopd8_1:=stops 40 [0x70be00b0beac00be,0xf7f31fc5e47f0800ae,0xb0041cbd2911fd59c7,0xe5f861072fc41f817,0xc208397e20eb0bf042,0xb3030bdf03f0839a2f,0xb30f8bb31a0bb1060b,0x62617690c176602a4b,0x48feb86f5c3f8dd8fe,0x8c17e18c17e2323f86,0xd17e10c17e61617e0,0xbfa8feaf23fabb8fe6,0xfeff63fbfc8fefee3f,0x3fe8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1487 189 [0xa07de79fb036c39d9,0x109540417619f382a2,0x42acf838619f38e208,0x10212b00b39d9f383a,0xf3fb2b3e13d84ae024,0xa60e04258010359e79,0x8c67c2590cf94084,0x216121f784e33e12d,0x6484ba025c0492096c,0x97c04bc292de924bd,0xeaf1ff4d04c0020509,0xf4a109887bc261093d,0xf100748f40d200648,0x40a148429041001f40,0x7a0c58f417719f382a,0x9fdafbc1c4013d0660,0x84057de908520f50cf,0xa6befeff4845c33e70,0xef09907bc2631508ff,0x14245084ca0a12286b,0x96f281a284266050b,0xc0e7655e1084ce2de1,0xa0411401f79e7ec0d,0x3817800b88056802a6,0x5b7838a2df50834802,0x50284ae0790381d31,0x10b78439fbcfdd6de1,0x6f09a05bc2630d0212,0xd400dd00698032866b,0x22a0105007d803c801,0x2fc6c12f0094004680,0xaf8057817e360b90,0xc00bf805e802f20172,0xaa00d280664031c018,0x1ba0134806e0036201,0x413fe136009ac04d40,0xef00f58079403b401d,0x26e01058080403f801,0x2110138809c004de0,0x402720117808900430,0xec0275013a009cc047,0x4d00264012c8095004,0xe4e9cbe2b34f8e2a78,0x7e7c702f6267b4e9fd,0x9e457c13c009e09dc1,0x93a766a9f1cc13d060,0xd5aaeafcf9f1d4e9d9,0x8cf9f3e7c702f8227b,0x5cf8eab044e13d8081,0x8e05f45cf709f0272b,0x477609f8304fa267cf,0xd9f1c13e78271dc236,0xe98eecf8eab57c13f8,0xf82c8eb55f04a98e89,0x3de084238ac572ca05,0x5f5a54473382304ee,0x748ef04f428111c280,0x7c5704f04f4ae0a084,0x8613d09e07bc108471,0x94f4278a3827f0d1c1,0x69e18e29ee3c7f17d8,0x1875f467827a11c53d,0x94a05fc2c8fc58e51c,0xab270a0c55827901c3,0x5a09f40618464e1420,0x97fe31e31eb456194d,0x69d3850c0a46cbfe11,0x1d5ff8f18c76949d38,0x9f806184609e8172f3,0x180112dcacbff4d5a0,0x8118d6dc28716ff2dc,0xa11a8d6bde0a244428,0x44428c110a2c448828,0xb851e2b6e4147020a3,0xe5b8304165b850e165,0xbfb852229829009ea8,0xb05263de6b70a485bf,0xa54505283de66aa7a,0x809a614b82d052c3de,0x32dc29a0e705322829,0x4e820d25b8538029b0,0x614f8f269853c3ccc1,0x5401e3b0a201476c9a,0x8294093e38183031d8,0x215100a84148ee6ea7,0x4048854802442a3092,0x12442a7015301910a9,0xabf1d49a6154888550,0xe7c742890b330aa816,0x604910aac53cf052a1,0xa583cf9f0ab492215,0x893d3ea782ad05aa9e,0x229e5f8ea94cf055c0,0xe3829705f0b23b0947,0x105477527910abc14a,0xc014f8e0a6014f8e06,0x34c2b11d23b5b3910a,0x4c0fd5048856423e3d,0xd18e79415a029e0acc,0xe782b5193c14c879f1,0x267c7030a2dfe5bd69,0xad80cf91dcda4f0534,0x2910cb10adc163520,0x78415d020ae456215c,0xcf96e0c302996e0c00,0xad85ca0a844ca0a6c6,0x80a419482bb030ab10,0x442be110af44421057,0x92dc882c00520afc1,0x2ab6e14e019f2dc2c1,0x1a8fbc155888544221,0x82c404161828c42c21,0xe2bf2de216308858a0,0xb0b1c4635553e5b830,0xd055c286442b5155b5,0xad450560229a615782,0x484eb10adc05902310,0x59613a9057602ca016,0xa718859a2245bfe588,0x1b0792dc934c2ce118,0x30b3c0658943aa2c4a,0x83102e5b85a0032914,0xa3118dbdb840edfe5b,0x4446a1d6bde0ab0442,0xa2854aa1c42071220b,0x2d2112818903083520,0x13c71c14e82905a60,0x8856c0baa8c46782a4,0x84108c885aa02d415,0x16888effc53ca415e0,0x482d709a616b08c4a4,0x35cc28b15ce216c089,0xc502e616d00b6404cc,0x54a0278e3829e111c0,0x62b10adc17ef4625f0,0x96215c00910b7005b,0x57abe310b14057a231,0x60b58269c430c2cd11,0xd14cb10b6046216e86,0xd34cbe0910b7832691,0x19938a616f84d31910,0x8b01ae6146019985c0,0xf00912a7ef044ca381,0x8944fdfef8c42c6015,0x8c030b5fa9051a2a51,0x5a0aa416829f0f281,0x70ae450562065442e1,0xe31520aec05c408838,0x24f29057e02105c802,0xb94442d6041861670,0x2e60c9a4264ea49a71,0x84d318419538a69d68,0x381424c2e8118a6173,0x34cb41133958ff520a,0xf2905800a45cb85741,0x71864773731c445134,0x7aadd1c11a61bb37bc,0x193e7c76ad5885d236,0x8c6aa3139513e782ea,0x9aaaac13e3ab55884a,0x3e3b56afc755ba7c75,0xcd54cd5a99f3d56c9f,0x2eb011dc211deac93c,0x3443728cd23b5b189c,0xce7cf8ed59df3e386,0x9e0bb07be7cf7bd514,0x10dca30cf8e6689412,0x2acef8eafc7718d]) (by decide+kernel)
def stopd8_2:=stops 40 [0x27e5e8c13f2f5ffc7f,0xfc109f97e184fcbf88,0xe68bf0827e5f89fac2,0x558fe2623f8b18fe27,0xb1078bb8078bd783f8,0x18f17e90f176782a4b,0x10f17e79617e08f17e,0xed80fec2017678d17e,0x1fc4047b802025db01,0xa47f14f1fd5ec7f0ad,0x6402f4a4c7f8011fd5,0x1402fc3402fe0442f4,0x1c2de02c2fc1402dc,0x2402fe]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1448 746 [0xe629473c13e7cf9f1d,0x4235b8c6f758ef5a39,0x8d4d1dc2374770d236,0x5bc9a613d2a75a19e5,0xa7c758bf1384aafc75,0x1084f158b4f1d5aafa,0xd69475a98be4f4f194,0xda134cbeb4a18cd295,0x5d7c5897cf1d109e85,0x847186e18633d09623,0xf0c74729e09e9730bb,0x867ab14d32fb129e84,0xf663867a11368f1de3,0xec71d8c422613d2a75,0x186c328ac5a2b55070,0x3c6384a6594ae34a3a,0x8e958655593ab269c6,0x5d9a3a9c78c4226564,0xcf766aa632aa984a2e,0xc7abee33e7c72b6daf,0x9e0cbe0bc017d520bb,0x798af82f2013c1788e,0xf8eab4d09f082f4041,0x417a81855f05de067c,0x782f719282f615a0ca,0xcb7565b13dea5e0be0,0x87bfcf70be47bc33e7,0xfc01030bec07e220be,0x7f008185fa038840c2,0xc0005fe1e7bd482061,0xbdfdcbf2dd586c4f70,0xee18102fbccb70c047,0x1820af82f00181829,0x3071520bd4060c0305,0x102fb86121e7b86100,0x1858f1106142bee18,0x61e3c18700c347830c,0xe7883120188820c400,0x878e55db52dc301033,0xe3ff29e08e29f3c189,0x615f8e60c583062a2b,0xc317131c17c84e9c2f,0x193c18c0c8e559a33d,0xc6c0cf06340278319,0x831e110c74244e18e0,0x2164704aafc75063e2,0x5f8ea93be3ba106121,0x2cf9f1caab5e383020,0x864225f2fcff3f0c80,0x9064603220f1d54113,0x2f11ef0425f05de0ba,0xa34e10614082fa0108,0x3c18c809e2b8b531ca,0xc9406482312d39c3,0x3bc194089483270193,0x17802ebe0ca806521e,0xdc253e0bc87bc1097c,0xc2c7bc17d80fde0b,0xa570658032b051c186,0x8d009e28e3ff68e54d,0xc1920f065a3ce717c1,0xcb417c19408c432e0c,0x7e0c3301e0cbc17d10,0x660c987832d05f5c70,0xfde0be025351c1988,0xea935ce0c38061a3c5,0x3a474be0cb479ce586,0x419980cc85482f301c,0x2fd018c20bd406682a,0x95169c20c40061e088,0x66c03350308315032,0x1949c33705a0c781,0x57ff10ce0443241419,0x86760833a0526bff08,0x1930a4e9f3fa8e8641,0x172ef1dbff0cf0462,0xc48062208a18c20bd,0xf3f2d063e08316071d,0xeb1c11abf1c52bffcf,0x3d56e9e66f796357de,0xcf8547756af833d1f,0x9c3131b1ca7b62532d,0x5895b67833f171384a,0xa080d00348fbd18fbc,0x32c4342058a7a7d621,0x934c34415886860a44,0xd539a92996868a0239,0xe0c4c153868c18e532,0x21a404ec9c347011ab,0x4434b0cc1a500d2456,0x1660d384434d110d30,0xa4221a88886a0034f1,0x65a53cc1aa060d4c06,0x37bcb19a38235cf8ea,0xab57c1aa819eab44f3,0x11abe39eea6b567cf7,0x81e0d5c799835614d4,0xf8eec1ad060d647835,0xeac1ad88dc77531ac5,0x1835c0560c6314bdfd,0x112ea7555867835d1d,0xf8eab06be3c5f835e0,0x19238237bccdef3354,0xabe0d807cf559df1c1,0xa8ee1b082bb8423bd5,0xefef560d8845a3b846,0x8278e324f2c6a79acd,0x8eab78bf044bbcef15,0x783ef140da7c7296d8,0x10329eb7f78a0733e,0xd9046a3bd58278363,0x4472c6a69acdefef56,0xd432b04f06eff1dc63,0x3651e2b5cf8e481844,0x167cf8e529a91c51dc,0xe119dfe3bb3ffb06cc,0x318347019f828c138e,0x5f15bfffcd18348d6e,0x2027aef3bc5619e38c,0x73e7aac1b50f47f06d,0xe0d203c7292d996ecc,0xdac6cf0673c1ae839,0xd648160db4306d82be,0xb06ac0be0d38147290,0xde62f93d3cac708bea,0x6dc022527ab1eac73c,0x1b802d60422436f058,0x6ae0be0d3c4467a102,0xbc31213c1875f31658,0x478f5097cc5a4f165f,0x25961089894494f0c7,0x45b48b43711b291684,0x3d1ef14272916a8eda,0xaa8f0d7e0d40068603,0x7ef065db86e43c5961,0x61fbc586c00a90d781,0x28f1cffcbed6d97c19,0x4809efbc1ba08e1b98,0x83750ef06d63d1fc1b,0xa5de779c94f8b0dd87,0x303d21bc0486ee0a1a,0x7cd1e3d7ccc59633cc,0x88cf4204226916965d,0xf1433890d6017c1a88,0x348b467cf04a5fa3a4,0xf013c1a90a8e519b50,0xf3c1b5079e0ce7835,0x92636bbe1bd077c379,0xcc1a980d100c6515ac,0x2ade0dec5588835914,0xa860d98061846f06f8,0x1a8d06d8063070ec18,0x37d01bc80ddc44b897,0x1837d0118]) (by decide+kernel)
def stopd8_3:=stops 40 [0x77862de00c7f8068bf,0xeada3f8c48fead63f8,0x323f8779a2fc207797,0x8f58feade3f8d68fe4,0xd17e103acbf041d65b,0xf1fc6bc7f3c11fc3ac,0x702fc6702f42fc7f17,0x5ff00d52dc3702dc3,0x45f84e05ff0585f82e,0x2a3f9878feb063ff03,0x8a58ff00e3fc028fe1,0x88505fa8885e8c505e,0xa4505fbe5057a8945f,0x284c5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1451 894 [0x356f783f7b256addcd,0x97928725d4634562fb,0xb9b4c6316f36d596bc,0xcffe186118894374cc,0x15d5655b662e5db636,0x1aa8c46534f8e2b2d7,0x6ab109512213e7c763,0xb16689f3e3aee37a15,0xbcd79f0b250b31f31c,0x832964be07e7cf8eb,0x81996ef034a1aff023,0x3ef9aaaf188cf6cb71,0x816ad20631a8c42546,0xe592c9639f6a4b5c75,0x522867035458943b96,0x13c53e5bbccdb81c86,0xcad58550d606350eb4,0x90c0e92ab942287293,0x20c37aca157a965792,0x641d4bbc7582b0859,0x619452eb08abc96461,0xf81291564187358c26,0x13c122b3e7c377adb5,0x8e4647de8c7de2c4ad,0x205ec6b17e05934f35,0xd55bde884619e49f19,0x1832b658a0735031a8,0x8c73d702f736205b23,0xd0c4d98678206c1031,0x42303a842061031081,0xdcd0fc0d5820790819,0xbccdef3304084f1c0b,0xd18fbd1894f3378637,0xd58ebcec0c7d1f459b,0xe31d25a702d96c95ab,0x408610cd61039081aa,0x51e3d7c702fa3421cd,0x3ecc7de8fe09e9478e,0x4b1afb1f47d1f7df47,0xac5a6fad98207f73ee,0xf5586184620de6ad5e,0x5bd9660e119fa6b040,0xac23643ad750f1a8d5,0x6aac50b86c1e5b3560,0xa5eac95e63e4217a8c,0x5b664f4f2b16934d9a,0xacbcd65c237d6186c5,0xd9ecacb779f3e3a564,0x2546355189ca89e091,0x627c2801b5f855aac4,0x4a0ca59185ef15a256,0x625bb66a5e4f9352ce,0x6075b7081bcf96f01b,0x1081d040c2504f16dc,0x840f686840f21f88b3,0xfe5bd482079081e438,0xd5553d574f96f0336d,0xd5ea535e7706e6be6c,0x35fc455d3d52709473,0x74f9396e55cabfabfb,0xdb986c25bb04b732da,0x5bc2ed596f9296e1db,0x2fa3c7cd669b29ea8e,0x7dcc74f49eb473c13d,0xd3e639b2d9f47f47c9,0xd91e6c893d3ca47193,0x92d2543ad5844db238,0x44e4bc95312a3c7185,0xbc849e9f7282584b08,0xc6165df8ec3eda8455,0xe9ea964bc9610f4a7a,0xa2b59f1d2eda42e9e2,0xf798bafb8969731d72,0x659bf790b618c4f00d,0x2c678be94392c204ab,0x4a9894484f0c70c8f9,0xe62cbe3da5965f1658,0x11331c5135f663c778,0x1c278be966cbb7e286,0xf352af52668e84227d,0x76cc364499b0c612b6,0x2b6ba90729513b4611,0xa4c15842c9144b8961,0x2eb596cbc20c83c964,0x24f4f2934c752b2e31,0x28d366db228644b9b2,0x942cdc24aca445b2e5,0x25a8c4e55476767c20,0x4b22196393856f6e92,0xa8592906d098a7c76a,0x5f8b09f2b213e145ed,0x835ae3be58e33fd4bc,0xd12b7bfbd5b31b8ef1,0x4a8f59a78c1282364a,0xe7c2ab663e427b9ac8,0x210379f293c88a0633,0x663bb354209442164b,0x748e846c95a256a2b4,0x8f49d06eff1dc23047,0x139f1d28184f4a184a,0xec74d68411dd6164a5,0xb17e3b8c2af5c27cf8,0x38c4db18c9f11de3d6,0x8f59aa09f18318c41b,0x5b31f213dcd66aad96,0x36e3b2136e13357e15,0x3aa5ecfb3d28368451,0x29e8c4a5488d28ee4e,0x4d32ad84a189da5f2f,0x5274ed3d15a4a6092f,0x1c9f29f212b35ef642,0x74fe4e5f04a69e0947,0x2934ca7a72a476d0c3,0xab799f1df17d29e8e1,0xd929f3d75d7e504f44,0xdeaa3168ec8ed18ed7,0xc4ec597861996c63b,0x75504704a62a7bad25,0xf973823a52b32f9794,0x7959a399a5f2f09554,0x631c72a496ac7732f9,0x89ceb2d6d612830cdb,0xa0]) (by decide+kernel)
def stopd8_4:=stops 40 [0x50b0bfaca0bf04a0bf,0xf5851fe0247f5070bf,0xe3057cbd80d1fe02c7,0x6c5f0afac2fc10af97,0xcc30bf1920bd6c3f0c,0xb2ff30f7987fcc30bb,0xfc22c7b181165d8c08,0x2f47f1817a5fac38c2,0x617e10630bd0ff1fc,0x2517e33417e20617f5,0xc2fc605497ef8617e3,0x62fc64c2fd20c2fec0,0x5f8c0d52fc30c2fc62,0x56185f8218]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1835 1035 [0x96fb517e45e2f2282f,0xca3c768f1fd1884f64,0x6395ad8f1ca3c768f1,0xd5d6d3d2ad861d7d09,0xefbd1e6b4f51eb31d3,0x1e3e4befbd9f7d6609,0x99f67c63a4b6b3e11d,0x33cde62ed8619e6d67,0x57cc5f106fc567cbc4,0x2f8f1eacfd7c1594f1,0xd9a3c728f1ca3c7618,0x53da4e9e9a3c7228f1,0xfa3109ec94df420bfc,0xfdedac27a59b0c329e,0xbd678ad5f111c764b1,0xadbe4a6dbca3a3c72d,0x8679b29e2c1be37ebe,0x784f106fd6faf8b361,0x556a9f3e3a1597d6fb,0xab248d5331ca39eaf9,0x7b84f67238235bfcb7,0x4cf55ae799bde58d5f,0x6e11a25bd5abecf823,0x827adce316dc630cf9,0x366a184f6211aaa1d6,0xcd2df2cf2dc8aa3442,0xe2b55153959a7cb708,0x7a9e93d6867963658b,0xa5b846396e31bdef82,0x6dc2324b766196e718,0xf827a9e93d6867b635,0x97cc5d7cdecc755bde,0xf7d0c3f478e75fbc10,0xd09e18e89e95d9f6ae,0xd6f7d2fbdf7c5f7c53,0xc714f6be6f7d78e6f7,0xb6fe2fbe39e861fa3d,0x5abd5abb47708d51de,0xc6631acd6eb1b256c9,0xd5a3d78f56c9c69ed9,0xf3577ab663e427b5eb,0xcd30b72ef977cbbe5d,0xb76f6dbedb6dedf2ee,0xbdbb5b846b76b76b76,0xaf5ebb357af5d9b35e,0x71b271b2cc148eed96,0xca71c3f8ee11aa3b86,0x6c11c50309ed43ab47,0x355c5aca768cd1dd4b,0xc235ba718cd836a9c2,0x8eca7cd58a3934cac9,0x6db1cfc1a41876f560,0x2b7b95691dc2364775,0xb38cd9b4a9d63658ae,0xd69f356abaad938dd9,0x467c7756747704f539,0x1c96356cacf9f1d3e3,0xb458db96356cb48e4b,0xa01b13f86b269e4e44,0x908e64e118e38e7f0d,0xcc59b313ae2c2362cd,0x2d274e103ed96cc731,0xfb70c3ad04f046b7b7,0x41b4e31923ae1b6081,0x6094119bf6a4a2faac,0x8126c23be6b35a09e6,0x13c56705acc0290014,0x36577f708ef9a1aeb4,0x1b2c5f2c7708d11ddd,0x1ce364e310cdab7bcb,0xf7a29af3e7bd5bd1fd,0xd35046219a5f7ffb1c,0xb047365b3ecfb3e66c,0xe318be2c463147780d,0xb17ccc13c11804c058,0xf8be84f163f8ad6fea,0x8f1ead1182f20c309e,0x6e18653da4e9e3c7b7,0xb86315ddfb6c1004c1,0xf0c62c72b357e662ed,0x260c84f735f42338ed,0x6f7aaef799abe66380,0x944d0975f65356c965,0x8e00982926c401305b,0x998679bc33d6f79827,0x17ec9792a725bbcef3,0xfa6d38dfe9a56cb57f,0x44acf595a256a48c73,0x11927f4d18c1b14863,0xd64257b59ad8d5fe9a,0x6dead96cfb9f6ad96c,0x4ed32de9e6acb79edd,0xeac41bf798b374c9db,0x6ae703ad04f643cd6d,0xc503cac0f21e4207e6,0x8639ab1d23b1db8e11,0x9e6aab749453d5756,0x5b58e0c3ad57c58f5a,0xea95aef5764a3a3375,0x9189d93b14f044e9a6,0x85b54e41baa221b94f,0x2654fedbb7aa7619e7,0x3d7f7b3ec97c9d39cf,0xd5738e4e18794ecc9d,0x9413cd556f6f5456a,0x1da4de16c23abd5643,0xe7a9a728a7863a0365,0xf8e3a9ce19e80dd6ab,0x4f463adca9dabe2a72,0x2ba8b71ca1ba74fef0,0x97d09e09e94f16233d,0xa0db040ff8be84f269,0xe9b8b16aad9a18c91d,0x279ea6d046b749473c,0x861d504f55ab442b58,0x153968e3bdecd68bec,0xe861a7638eb74e9c63,0xb8b458d5823b49b618,0x411ccd5aab9eb69caa,0x1b4768b78db081f4f5,0x8c16e8627b7ab72d06,0xa09e6aab749473cedb,0x8be0c32d27ad1cf075,0x51d59b4aea0de26c23,0x36aef7f762d844e186,0x9ea6a74e128e37544a,0xaea8754e195390cdab,0x1f2d274f90f271c50e,0x84f3555bdb9693a708,0x6f2b6103e9c2564bec,0xf3e6e311ba0c308ed3,0xc6783ad57cf6b4e51c,0x7aa7cb9ceeee577830,0xcc9d3dbdb9538cab7b,0xea8de66c23aab2cc51,0x6cd844e18657570d08,0x6390b7544cb6aef7f7,0x83aa76ad38654e45b4,0x5f55b178bc2517d773,0x74ccf9b88c6ae5ac70,0x963ae6cbab663d59a3,0x6cc9e9e5658dc78e10,0xd63dbc728cf734891b,0x6d3d272c738d958bb6,0xc84f7218613df7a395,0x5adedfde2b57d9638e,0x86daaef7d0c3f314f1,0x2e6fdf4e78b118c575,0x84f3378ac5eb4a7823,0xbebb62f1784a2ff7be,0x119e945f9178bddc60,0xc768f1dc37e8f1e137,0x5cdc78e109638cf063,0xb478f6f58ef8b7c13d,0x74fef06184f5266963,0xa7ae74734da7cc7acc,0x65bdcd8477830cbef8,0xa7823830ca3abf695d,0x7d9f79436cfb3e50b4,0x7af98be0cbe255b5f6,0xbefbd90f3ef14329eb,0]) (by decide+kernel)
def stopd8_5:=stops 40 [0x830bf1870bf18b0bf,0x41862fcf147f1868bf,0x971dc25c7f083045f8,0x3a3f841842fcc4c770,0x20bf21b1fc86e417e3,0x85dc82fe046417f01f,0xfc4905e86d8fe1763f,0xfe8905f88905fd4905,0xa9905fbe905fca905,0xd20bf4d20bfb120bf,0x2417e0a417e1ab20bf,0x4ba3fc098fe12417e7,0x82885f86885f8a98fe,0x4885fc4585f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 1499 1081 [0xa78f1c32c7287e182f,0xf22f1784a2ff14f693,0x3d1e3889c2233d28b,0xb830c27a9a7e49e88b,0xc56afadedce3832c72,0x4960cc53cdef5bdbfb,0x33b423b255b08e8f1c,0x1e11701cf04706195d,0x67846a16fb7c96c462,0x809e0cbe76dfbc6834,0xd68930049701d7c246,0x634ced639df372c13b,0xec22c8a66113c08940,0x561849e9f56118c070,0xccce348846b0cc9e9e,0x830ca35b893219b4b6,0xfd1c489024184f49ea,0x7560c3125c09283d1,0x3a7a6287562957c36b,0x96af86dab071fde0e9,0x853308a01318c5f11b,0x34c82308c80b976116,0x189140360c32b696d9,0x1194d3e399830c4980,0xee508dc0bf3e3a50e3,0x834299da30ab492250,0x7b6508de2a424d8126,0x4f022c49d018624e0f,0x8f1484a00424f81842,0x66a906be128817c250,0x4ccd2b84a40251808e,0x938030d278a38a1bc7,0x538f094c3de1294330,0x5f194d2f832f84a102,0xb467cb72fbef095003,0x54849e11c04cf96f32,0xfaa424f02fcf7b97c2,0x34bea909440bea8612,0x5b906189543dea8665,0xb6e2388b7f96f32362,0x75af784ac142558f7a,0x1866537c4425684e18,0x31b567c09061895c3c,0x1862578886184af96f,0x4e059450da14c4d284,0x84ae042550f09603c2,0x418631830c4af041c8,0x2113e14c2dafc26608,0x2a5108424f039f2847,0x8c2a869e55f0618950,0x82355d5a18d918eec1,0xcc11cd1823b8962023,0x4b2111dd43ab55c186,0x6f3e3a6068476128ec,0x81644339112cc4c705,0xd42c8861968b1ab096,0x55ab49d3947760c312,0x2d553ad1cf15be3a5f,0xdad2c718c5f14770c3,0xa186cc93cd18a38237,0xad5f39cd918ee50c27,0x9e8368c31dfc318b1c,0x73430d98a184f42274,0x66af8e7dcd981b5f9f,0x6158cf5bde62f99bde,0x55def39def096c3c18,0xfce66f09703de12dc,0x4ba09ab09720b2b383,0x15225d82fdea8612c,0x6b061897a3d50cb12f,0xe324f99b2fb58bf3e6,0x8d55ed097e284be073,0x84b90c26000c309510,0x9f56130406184f6211,0xc46d16e186c18c6a86,0x1896c060654e18632d,0x6a4b76b7f96e25f008,0x4c2050eb413c72de5e,0x69e18e6382f381f998,0xc23830eb433c58f71d,0x312dc79339e189c21b,0x15498986134c62764d,0x75aef57098806384bf,0x5349e4d3b7aa7608e9,0xc7026302a7e1314551,0x509900b4113664e9c4,0xa53c31d928e6a61324,0x2c099428a184af7b23,0xc54f4e71cf05631d13,0x2e0478e73c58e51c33,0x9e97c50c27b31c13d1,0xcc1431aa1ff17d09e0,0xc74e784b31162d5584,0x17c26680c3aa39e2b7,0xb14704aab7bc2670ad,0x11adede23b57168b1a,0xbd3d50c7146aa6c11c,0x4f061ec74e78a9e821,0xc10de5af5532d27ad2,0xe777708e1300550691,0xa6f134033347099e1c,0x131338274e10df2eb6,0x6a8c4a0bc3134439c1,0x58e25c82eac26908f5,0x105e41184bb11e3842,0x4261048d6e13d971ac,0xc27bef47131427a4f,0x47aac26a009e89a603,0x83df4e78ac31d56135,0xe39e861f9ae3823097,0x2875f462505fef7d19,0xbc5eee517f867a12c7,0x474f41b4f4a2f13580,0x7ae7153136047a135c,0x7094e3c1f830cbef8a,0x2df6f0c278a184f075,0x3a3c71364336470982,0x13500cf0618474b6d7,0x82b57b268626d00ebe,0x8c5212f4070ed4c25a,0xe8348d2d3582764d20,0x1fa3fa389a2034f49,0xf9f3e3ac1d5830c4da,0x9246aa31594b2313d5,0xd849f1d2cb6dfe5bd6,0x8367cf04be62faa426,0x3e109bc084dd15f09b,0x157c26d829f1d961a1,0x3c26f8f7cf94191586,0xc4263aa427082f09c0,0x7c52136c1752138c09,0x952bb4e1354bde09,0xa13080c249e389a272,0x2909cc030c4e51ef2c,0xcc5d7c10cc7784e71e,0x37c253e13707bc1097,0xae13a409d00a3a3c71,0x5f09d604ea071d2b34,0xf047075f3f6fde351a,0x7bc276066139406184,0x5c2498f07e0cbe139c,0xe13b43307e0d278a1d,0x556b9d1e389c0129c8,0xb477de2875f3e6c23a,0x486327a7d484dd01c3,0x469c26613841127a79,0x9de04ee0308d36d6a5,0xe13c0784e515a0c610,0x60ea4187]) (by decide+kernel)
def stopd8_6:=stops 40 [0xf2231fc62c7f8868bf,0xbf0d50bf2951fd5c47,0xbf0950bfa8b0bf0550,0xca3e8728ffd07ea868,0x1525d887c5d8428fa1,0x18b71130bb4820bb10,0xfca0de507f1008b710,0xd17e10417e3d23fea1,0x88fe5423fc0a8fe20,0x682ec2a7417611e3f9,0x8b1ff41a2fc2682fd2,0xc6cc7f3411fc59c7f5,0xf8c7f5731f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 1420 1265 [0xe879f78349450ea456,0x468c75821136cb9798,0xa8e334f8e222863098,0xbdf3c519279a7c759a,0xc7631aa8c6aaa7c755,0x82b627bd6867c8d7e7,0x48e420633e7cf9f1d,0x19b73df312d5cf8ead,0x1dab23acd65e7cf8ec,0xa79685fac4b458ecac,0x4a084278646a3458a7,0x392d206211392f2548,0xd62b12f8b109e89e94,0x4494f148fbd188c480,0xaf8645a1b965c4a989,0x4d7c53d0812892fab1,0x96ac8e252ca44a184,0x951cd6a39ad0bf12b,0x12e2584a0e1e9ab0c3,0x621c63968ed05612b3,0x949dc746b2e312ca54,0x9686ba2e5e9eb0c30,0xd3cb8d4e9ce070b6c4,0xf4ff4fe7d36a1795a9,0x3fd3f8cf386d3912d4,0xa7fcd4390818fa3e8d,0x1443c704619f034ff9,0x76b44ecc9d3ac699e0,0x1cecf33274eb19279e,0xd4e9ce070d6c40d5aa,0x64e11aa17a1a9d3b74,0xa8721031f47d16619e,0xd3c0e1ed79f2ddb2d9,0x9381c8639acc6b25ac,0x2fc3709cffbf9ecb25,0x3cf9cf67de8d7e79ab,0x7ebecf8bcfacf6467b,0x98c7dee7f9f49f1d5e,0x7de3aabb8e09cfec77,0x58e63cff3eb239884e,0xeb29f1d8e36a3baf3f,0x7e7239f91c848e763a,0xf048e63e3d34f2122f,0xbc764e7b2f3d9586fe,0x979e24dfc37c8da33d,0x6934f35f65a7b213d,0x4f2daa481c99bcf97e,0xd848207decd66046d5,0xa8e4b569ba2a5b5a2e,0xf956f9ff7822fc731a,0xe5896a2f5d7d71a09c,0x3f50e425e7c606bd7a,0x62d18158dd439981af,0xb307b7dea11bef1c0e,0xa1a102a9b0ab6fdecf,0xc4be4d32d1be0fc3f4,0x1bf0406b118fbe7dec,0xe34da699d6e21f87e8,0xe1f87f95e4390c4937,0x1fa69e621a40d7081a,0x73c6f3eb03a2373302,0x1869a9d3d1ed4e9de0,0xe98b4b4d1e9d3b4bea,0xf29ededa72f5a9c273,0xc6a35109cffbd18d79,0x1e1e438fae50275e40,0x103cff3f92f3f9e7f3,0x81a9d3d2ad4e9ce073,0xddb4e62b53e53e6a18,0x6eb0818fa3e8fa233d,0x78e07486d7e06bd7a8,0xf4f9a9d3b269d3b64e,0x3129e4d3325a9f5feb,0xdb37e8c5437ef3dfe6,0xe60dc534d9b71d7faf,0xaf2b0271b4818c5437,0x3afd34f258e53aebfe,0xef16250d832a728670,0xc0e432ebf943086903,0x9d3d40d4e9ce074d6d,0x4faffafea136a18ada,0x250ca9ebfebf84f543,0x29ba87a8610840c206,0xe1f4c6f3e103ebf50f,0xe1e3361da2a6d3ed0,0x943d5653ab6d7ed872,0x9fe7e3ecd4731a0e2f,0x81d4b792875cdb66f,0xe59bc870e61be7f9f,0x2b09cf956f9fa87af5,0x21be93af3e9a61c30e,0x6254e254fc9a794e9c,0xf29a630b869a792e99,0xfc7fa97a6dd4b979f4,0x4d39eda6d19b53e7f9,0xf3fcfa6994bd486d32,0x5dbe7ca9f3fcfd5269,0x7cf8ef3fcf8c4c273e,0xadf3ccd54b1927bdc2,0xe3baab6bf23ab7be7a,0x1194196b35f025f9f3,0x84bef54b767beaad88,0x9e081b040cd66875aa,0xd682079081ec0e4f71,0x50bcf7d5da50d72fc0,0xa365a6d3465366a9b3,0x4f7c9cf72f88d691cd,0x4579d81afb8d65f7cb,0xad256c7566b258d7ad,0xab119f1d69984af8e5,0xe3b5f6bccdab2fc756,0x5048e635effbf939f3,0x4a22de6b55c20768ed,0x7695b1b4e46d58618,0xc2566a1e96b1951cd5,0x7dfa8e8741e6b35a0a,0xeb45cbcc74aba97a8c,0xbf7fdfaa2e91d9ac30,0x14f86e119dfe3b968a,0x5abecf4f8e664e9ce3,0x88ef2588658f827c75,0xd45fac725f9f1c105f,0x53e7cf86e105ff7f3d,0x5fafb253d92f832fa2,0xbdfb44f908ec211dd4,0x76d8d7750df258b0c8,0x6c4f694d3c9c8e767c,0x9f3d6e53d9d9f0df6d,0x3d908194f7bfbc5036,0xa86f92c5867c7162c1,0x90309f3e3b6f6bb]) (by decide+kernel)
def stopd8_7:=stops 40 [0xc34a2dc34a2fc9847f,0x2945b82945fca0d52d,0x4945fca385bca585f8,0x8f78ff02e3fca345f8,0x7be4c5d8da8fe6523f,0xfbe585f827c5f867c5,0x8fe16e3f9a18ff0323,0x525d9ec8ff0363fac4,0xc105497e982a4bbb01,0x8cf8ff03a3f854ac2f,0xe1ac17e92c17665e3f,0xe12c17f61617e0ac17,0xfa44c5dc0f8ff60d17,0x240c5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1376 518 [0x9fd67cf9f0df3efe7b,0xb3c2bb0f1622ba8f17,0x417e63b9fd34c5770,0xa567b8fa25f0417c25,0x4d30898c4a119ea8ec,0xa18e89712e21122bc0,0xf1417ea8a0be10fbc5,0x8cfb45761e8f857011,0x3d24f6b491a06e45f9,0x3e3c57a1542bc8896a,0x15ec1758d46aa2ffa,0x1a8be2bf015f4162be,0x948e4f0afe02445fe9,0x8ea8be13e3820beb3d,0xee31f78626be2c4be9,0x7ab169e8408b000b29,0x69629a611312892846,0x8456905f05d222319d,0x8fbc1c7dc5811e2cb2,0x887e4d315b41522b58,0xceb458215675ab0dc3,0x4d27b5f1c679b9675a,0xa22c20f78583112f93,0x6141522bd82c22694f,0x8678b14a698b0c0b11,0xcc7044b3cd2cb2fae3,0x910898c6a92f8a1844,0x4f7c733cd8c458715f,0xe9a62c4049f1d96998,0x46a83876226ab00db7,0x458b11f0b143d11624,0x30c5711517fc2c60f4,0x7c5fc8be118068aee0,0x71a8d07a0f551d3c71,0x458e112e22bd816341,0xe9a62c4016180be2fc,0xe4d3f269c534e93a8b,0x1189c74e9c21be29a7,0x86f28be98b1e0b4cb,0x2f8bf54ea2fd153622,0xc5f17ea98be2f972a6,0x59aa96324f7b87fe07,0x3e1bd5bdf3d11b67c7,0x197c2c80f1c17ebee5,0x417f67c37082fd4f6,0x4bf13dea2fd7c2c88f,0xeb55f17dc2ad133dc2,0xe67b8a160be081b040,0x648040eb2f8693dc30,0x4c24f72d4c97e21031,0xbb4beb4d1e2ca0f716,0x2c059515f0b2023ce7,0xc73dc23bee7b9c778b,0xdc6784cd142408ad57,0x7f85981e165c55de93,0xbcb49d38b32027b8c7,0x7c625f463ee2cd097c,0x557c73dc23bf67b847,0x99c1389042aef101c,0xb0ef2fb87efee5884f,0xf88b3a222ce0abbc59,0x9e1d3c10fcf9f0deae,0x5a166c24f0a180e785,0xc2d1016840b40059f0,0xd28169024f75f0b463,0x3816987cf2bd5e5f62,0xf78212f859005d7c2d,0x7bc2cb80c3f4622c88,0x2f850d033c2d4816a0,0x557f85aa02ce0f7929,0xf116a857c2d185797d,0xe0fc18b583c2d58686,0x16a857c2d7088b5a2b,0xe8d4f7bfde33dd7dfe,0xce8f79292f85980187,0xf77e7c74be16a87bc2,0x49571ccc9d3ac698e4,0x7bbf3e7c76ac5f8e66,0x884af91aa8c565248a,0x2716bc3b76905feb55,0x75df1222d80089edc2,0x5deef9f1c11de11db4,0xc6dca50b62227cf8ed,0xad27a4a0c399428788,0xd44250b66285b20103,0xdb4765f59f1d18d4a0,0xce4420733e3824be11,0x6828b12fcf9f3e3b50,0x2a29a62da8ad45650b,0xa2c427cf8e8613e463,0xefad4534c5b615a8a4,0xcf8e0e3177bbfe3b08,0x823bc23b08e9635778,0xb1a16dc4c755de13e3,0x3e8c42588ad6231a2e,0xb902dc00998b6a030e,0x1a16e84472bd5e5cc5,0x34e22db048488a200b,0xeb14e3157abe31aabd,0xf14e934ee3a934e934,0x251deff7d53f64757d,0x66aa58c93e1bc6354d,0x3e1bd5bdf3d56e9f1d,0x4f61f1625f5685bb09,0x6f404f0b783e7c37cd,0xc0cf8ed2698b7c2be1,0xf3e3a196a232abe16e,0xad0b802bc9a62df8f9,0xb55f17dd3dcf7cc4f7,0xfdc30ca7b963ef1c0e,0x18881c6a85c202e080,0x817106cacbc8ca062e,0xbc1097c2dd82eb42e2,0x2e10aa59e884a16f07,0x685c701862e308c6b4,0xca02e4869efc2e4089,0x4be19108721be4bec5,0x88b7e129f0b7a3de08,0xb6053c2e60172c7bd1,0xd1542e300c38861c45,0x70de2197c2e408c45c,0xe7b17385507e089962,0xfbc513f1534a5e1be4,0xfad0b7c03878959791,0xaa4f4f2d3bddf5a4f4,0x17400b9e2a9df42e00,0xc45d1111718506194a,0x5a77a699c7683ad061,0xf63a18ba42314d3287,0xef541132d0612932e5,0x634c737ed78e08d5f8,0x5677c714328d91c50d,0xf1cdfe91d84f709f1d,0xe1332818ba602075f9,0xc7dc5d415f8e08544b,0x1aaac45c2012228902,0x5c44b17580618baa23,0xb2f8bb2222ec019117,0x7c3588bb60b1176844,0x550497c5dc119]) (by decide+kernel)
def stopd8_8:=stops 40 [0xd2042fc98c7f4808bf,0x8fe1263ed21fd2522f,0x963f8c28ee29a3e8a6,0x9a61761ce3f8658ee1,0x12617e0a617e1a617e,0x847f09f1f827d317c,0x7ff07ff898bf2651fe,0x7e99617e09317e1931,0xc305697e98d17e1131,0xf9c3f869c5f894862f,0x862fc30a097e18684b,0x2fc305c97e14e3f853,0x8bf203f86205f86167,0x841]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 1648 1501 [0xf213e3bc86973ae133,0x30e3128658998d2c7d,0x588658b5613d9aaaac,0x9b5f99fbc98c731a87,0x1aac67c8bdffcf8ef2,0x33916acb1a8612c58b,0xa6cbe10086090c3cc4,0xe8db09b98b46010c3c,0xe69061b06b0353e53b,0x61bbca1d46a3441b4c,0x65061870c32ae398f5,0x2db1e11dd50497c30c,0x6f2245b8c4a19cf8ef,0xbf004505a281d65fa8,0x9a9d3a40114794d97c,0x3a7697d5d61b53a7cc,0x3581b597ddc6969a3d,0xf1f1e41b626734ae0c,0x61a16ea2125f8c424b,0xf18e63e31eaf245b88,0x5fac430d6bacbf55cb,0xf96d89ef41d65fad56,0x8b2d3dccf6fbc13e5b,0x3e7c74830f3e0c3cf8,0x9b34a514358c93dee9,0x9ef562fcf14358d33d,0xaf8bef9b3567bf9ad8,0x9f3364a7b8cf061846,0xdfcf6c40b061e7c187,0xacedad5425f7ce1ab3,0xd061e4e04a7b8cf061,0xee33e7c37f3da33e7b,0x612fab59c9e355be29,0x7aa1ee6cbead64bea8,0x9e7bfa2d89ef41879f,0xe6c34be0c35a9b5aaf,0x879f061f06fd55969e,0xcb767c77d26d7e4741,0xf35a884a5aeb25f946,0xc3a0c655434faaf830,0xdc23b2aebf3dda3790,0x551897c571693a7c97,0xeb55f1cf7f59af3df3,0x688b651d381c6ab350,0x84becacbad57195d59,0xaf61a323884abafde0,0x6a92b294713467abbc,0x650dfd9896b218798c,0x1097d1897c51b2f8bb,0x13dc6375a53efcdfbc,0xa33d5da1bfbcd2fbae,0xb8c7354d594309e3a1,0x86cb46db28ec432f96,0xe893651baa2ed87ad1,0xe57c0d1918612a5f97,0x61c7317ac339473b4,0x98955f2fc757de83ad,0xd6d67c77bcda8ecbef,0x1d1e9a7939120dac8e,0xefef976afabfef372f,0x57e0069c7009c004e1,0xdc2393a6a7609a9d5f,0xf57f31f78fbc55f57f,0x8eeafe55fcc731cc55,0x3274eb1827c704677f,0xe7f33ab3be38a36473,0xc58b163919f3e3be36,0x9ca7358e63f221897,0x22c325f95bb761004a,0x9477f5363ddd555de9,0x8d5df54b22ef77ac97,0xc8c012847e63136d8c,0x1280477e401287d4d,0x14da58e68f4e9da5f5,0x58969446a7631b577c,0xbeb458e63eb16af355,0x5deefa8d4423beb1ab,0xe7577e5df1cc73577e,0xbac6bac7106f3cc212,0x53cb10962563631dac,0xfc1aef299d52d6ef89,0x35491b091205aefa8e,0x25ce39895df90c3cc6,0xc46782158e28de7984,0x7ef3d694c7eb8c4212,0x1f7ccc77e8d2e75ca6,0x639aa5aca1d624334b,0x1c4378e2fa2196295c,0xa38c379e61084cf354,0x1da577ecda9beeb4a5,0xe03ad8401f04625132,0xe59b430d8898bb603,0x8b611de5a48ef26d87,0xab5de5007c15555bbc,0x671a9f29e356bbddff,0x74577fbe6a398d2a8d,0x83abbc30e398d561d0,0x712a650f29d38437d6,0xf1fca6f2bbc3cc629a,0x72a6c44c71b379bf1f,0xaef77d4df577986cb9,0x7bbdde31377bbc3681,0x16699b3118dfd35920,0x6d28d98f1f2d962f86,0x2113ef1688b4ba7529,0x61282310f0b211392f,0x4ad12a3c718473c759,0x9ef867b522fb31f25f,0xf2c739518941794720,0x982320c505f96c8464,0x9a606d63e4b18db235,0xd1d186c7a7478eceb5,0xa63be427b98f909efb,0x4ac1b464f4fab14a2b,0xdb435a3b84661ae3be,0x8678acd034e34ced58,0xad9f47f6427aea7555,0xb2592a21a44119a3a,0x69458f159650823403,0x11a8591f822725e4a9,0x8bfef462b2b3559094,0x92668cf64b8e6b3458,0xf2733f044e4bc95232,0xd65d47046c39fcc35c,0x6255b79f2c4d069c89,0x9cfe534f31884a9cd9,0x72139f08631cc68b12,0xe19cf84a3bce4771cc,0x991a6dd62339f2fcf8,0x432c73129cf8423239,0x43ef179f68ed79f8c,0x391e6b3545f5629fef,0xbe369b5f64ba9411b8,0x9896abd78c4b44036a,0x207e639897c129a3bd,0xd36317acb88e08e024,0xa1f1089ca69844d629,0x7a11c848c0fc878784,0x4bac971391f31e3e42,0x9a5a7ed2f2b2ed965e,0xbcbca53ef2cb0ca930,0xcd7f21135cb2eb844d,0xd26be11d0579cd7ebd,0x7c94762f456c7e4db1,0x6c7741a93d22ebb47b,0xe25fbe6b35e39a2d87,0xdaabcf66961d4e6872,0xf7e4ba8df46c9c6956,0x587089b7ed7d5abf29,0x11d867c200842aaf0e,0xdb76dc06e1b6700420,0x375c98abb536dbc1ac,0x5da7db5536a685b4d8,0x2fcbf67d9f8d4699f3,0x2bb7e430cb26d946cb,0x19fc975cb2fcacfdbc,0xb2c633e10ae21]) (by decide+kernel)
def stopd8_9:=stops 40 [0xf0df1fc306f97f087f,0x16e08317e287f0c28b,0x8fe18e16e19617e083,0xca3fc118fe68a3fac6,0xe1f810e2f8106a96e7,0x97e67208bf0429e5f8,0xe08f9cbf0fd1fc107e,0xd921fc9022fc11f497,0x8bb0488bf243d92045,0xc2fc10d997e887b048,0x82fc1102fc12c2dc12,0x4045fd6045bb81fc13,0x898fa2263f82345f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 2064 640 [0x4f3323d68467e247ad,0xea82fcbf0db8064a13,0x10319f006c103ab3e1,0x67d32fcbf13d85b864,0x7d01d59f8840e82075,0xf0c32fcbf28cf940c6,0xbcb2ea31482f287119,0x7b3e58cfc12957965a,0xb195c2693d88da420,0x82c30ca245a1058a4a,0x1c68d020224680033f,0xe8a1c4a1b143228672,0x121c6943f7861abc30,0x3d0c98269c7a8613df,0x4d43afbcb2e5cb2869,0x54634c44d5fbf48184,0x9cb7c4b6f67d9f19e0,0x15fbf86ddbc27df965,0x40320818e40c680631,0x5803258192007b2038,0x5a202be814980cb806,0x19980cca0bcfcf2dbc,0x96de340019fc1633c0,0xf96de58d06068205e7,0x343021a1430d080e7d,0x111a2450d101868704,0xd73edf6fa1a2c4468a,0x3efd5e333019942cb7,0x80b5c65a7dfc26edf3,0x5867e786de03270176,0x2698127409182b6f0f,0xcf149c6789ee04e60,0xd602e38adbc57e02bc,0xd182b6f18780bfc05,0xa5bc68f03470cf1a34,0xec26d230234802d204,0x2e869105c4b2fd1a9,0x58c57fbc5842596349,0x19f40754d55feff796,0x3d3c22468d034602cb,0x96594254d4233104a5,0xf2c58d1a4c6c8b1a10,0x470b60474916360b6a,0xc63c11e386bc0b0ca0,0x11c4a1013d28f1c8b1,0x8cb20650032602c4e7,0x2c0695034a02c56b05,0x802c699034c01a5c0d,0x405c815578b4615e2b,0x196115e30f817fc0bb,0x8633d019e41610955e,0x9a0515e34181a08065,0x9efa8c520beaaf2846,0x4a427bd5e596af2cb4,0x3e8a4f7bfd250233f0,0x34702ca18c4fbc586,0x8d3602048a04a2468f,0xfb815784232decf840,0x35f03190af9205fb76,0x468adbfc31e818e878,0xf7a31f463ef09a83c2,0x33d8199c563e8fab6f,0x2357e0425bc31a0406,0x5f240fb84f0d381e38,0xd1b3cb1ae799bde58c,0x1b8417c3f0356a8469,0xf4625f1417e646bf3e,0xc40d45fac469e0323e,0x1b54309e9cf3c084f7,0x31081d040cbef19e08,0x96393de303a8420610,0x845794235001a7c7c0,0x13df79bdf799273d50,0xd18fbc2bf8284bef7c,0x57ec0c7d1f555f18fb,0x8c469d0d02315e589c,0x42af0846a1010234f0,0xa108af0846a2150218,0xef7c13d2f7d2f7dafa,0x1a94786a4035188c7d,0xcb118af8fa3eaabe31,0xf1a9c078d4c2a2faab,0x522a8fe35402ca10f0,0xfe108d5403d2972d8d,0x1619588e16c88e8fe8,0xb1ab4471ab0471aac,0x7a1d20084371058d5c,0x6af0589d023894606,0x806b3035901ac40d60,0x2c6b7035b01ad40d6,0x2c102c2294809635c,0xbba05c902dc04a45a4,0x5d01ae416310018000,0xa11af026a9f1aec163,0x7a0211a8815234982c,0x7e1235f00846b9058d,0xc0d8406c10360048d,0xb1c0d8c06c5036201b,0xf70d8d920a8fe36401,0xd1fc211b2c0d9413e9,0x32c017700b68651f,0x9f4f881603da01086e,0x26b01290091e04150,0xb4a058001089f004e9,0x17780b9405b909f4f8,0x29f4f8d20062103008,0x427c6cc011ae8051fc,0x1b38078784a1e9f1b3,0xe943c6ab01e1eef50f,0xbe1b4078b2c6cf1119,0xb44165f04488c20b2c,0x5f86d205bab1da3c71,0x2a7c71229502c6d30,0x51c35608e11c59636a,0x14f4373033c3688afa,0xe40be09eb563a4f0c7,0xf886194f7c5f435f06,0xa12c70e3c7afa31282,0x40bc5eee5178430c67,0xc6d5058ed5f4a2f1ab,0xeef09d4027a1ba08f1,0x52b11c6d711fc36b08,0x1de3c71b6017df1cf4,0xa3464d62f8adef15d3,0xdb111dc23447709589,0xbcef1582784eb0d183,0x1e10943eade8fe09eb,0xb05f0db402786d901e,0x5795226e0f798b2c6d,0x78803c31e1b70252af,0xde09e943c6ae058470,0xa7c51213c51c36a82f,0x1b74078784a1e597e2,0x3fc4f4a1e35782c67b,0xb108916f47bc5893f9,0x7e2a6251233c36f02c,0x65331ac40d60126659,0xdbe2236f02ee39c3,0x1160c16229601911b8,0x1088b9622948b5023,0x211f1e37082f934e23,0x6234a088718842446e,0xb8861862948dc62299,0x2d4859f3e39bb633e3,0x230182c45cc058d63e,0x358f8dc812446950d2,0xf1e9a637282f8b1096,0x711efc6b30359078f7,0x11dce1b481671efdb3,0xe0e944621ba82b86d6,0xe7037302dd1dc13d08,0xbf71b8013f8dbe06,0x4b00488dd21358f8dd,0x182a469605c46ea111,0x1188dcc0b1bac46235,0x11808446ed114a46ec,0x5b88f7e91bbc246ee1,0xc7e3e206038e38f7ed,0xa4404709ae13892013,0xf7e35208c7e3e34b81,0x8c7e3e378088dce22,0x423e378888c06222a2,0xbc1097d18b4378f8de,0xfa311bcc253e16047,0xd1b2fb1ad40d68127b,0xf405c46e0036f8a86e,0x53e161017c29682f86,0xa81888785df1e16e82,0x2311bdc550dec3c37,0xdbe0e1bc46f505f0d3,0xa5a3de7bf7bf1b800,0x7c786f9094f86f81ef,0xe06b60f09fc6fa1e17,0x82ce13fb36d213f8d6,0x37605f0dae23fbc369,0xb05fa3f867a1d30f78,0x345d246fd058df806f,0x4a0a91a64165f0dfc1,0x7bc37d82c6ff1ef0d,0x936f3e7ba4701091c0,0x4d8142488ad57c73dd,0x86fc1e27ff550d2428,0xf084a1f43818a1c087,0x1897cf7e31c38200f0,0xae016133f782246101,0xa98de80bac527a50f1,0x8c520be29a654c4226,0x3d0811ae816502113e,0x59637e02fc37382e2d,0x87da102113188c4842,0xc706018638280818c,0x87da508e0e02061084,0xb47fe1f6c3ed1ae43c,0x8693d0cb4269c7390f,0x58df606f5037304cb2,0xa8650d521134a45aa0,0x5fa878e1003c3c250f,0xf58369a878d7603c3f,0x27238e1423c71c2404,0x1059638602fc38582e,0x37e82c6f6037402c6e,0x91c34165b14b14bc16,0x957abea91a340d180a,0xcb1c381521c38ce612,0x3eafa121fdd370fe92,0xe2596115e1a52c54c6,0x4b0fe35e048487f2ab,0x48dee06e9091b8834f,0xf19cc0448a601237f0,0xf0548d341292e5eaa,0xf8e2221fd238804a47,0x92f492de9c87f72dc3,0x4d26238988a687120c,0x2bcb97578ce60a2bc3,0xe8f6b0fe115f121fc6,0xabc40d013d0cb87a16,0x620ba44ec1e894a3da,0xb9a2aaf161424b8a,0xf19882462303020178,0xd55e38a0579749708a,0x5f4c0af6c211af43c0,0xdfc40e1e1b60786d41,0x8e2c0238a8081f8dfc,0xfd11bfc786eb11f040,0x1c0717050944cdfcdf,0xe302a11c3c1bf9bf8e,0xd2818e34020638c808,0xe408d1b300d7c02408,0x6ee098995eaf5cdabc,0xe03728af47f470e9c0,0x1038101c0050de206e,0xc38fa3e16180a68057,0x5e388008af28748af0,0x2c238d88961c38e281,0xc30eaf57c470d038e0,0x3ac1ad487557861870,0xdbc71d01fa31f47f78,0x241ad2abc32ca1c4a1,0x5eaf2c1ad1b340d7e0,0xde13a0ea006f009899,0x44c70303808a1bc80d,0x197286af57972f5578,0x83c704619f02af5786,0x78a1ac649ef709e1c7,0xb54238a8e9e286b1ba,0xe1c7c7bc702b1b881a,0x619e0c308d508e403d,0x2a11c58040c430fd16,0x30618e42]) (by decide+kernel)
def stopd8_10:=stops 40 [0xfac10bf21d1fcc6c7d,0xa3585fc12ac2fc30c7,0x223f888ac2fc68c7f1,0xa1fed2c2fcc75617e2,0x4e3f84585f9c585bd,0xe10e17e1023f9348ff,0xc842fc204a97e70d17,0x5bcbfa03f84a05f87,0xc1fee042fc209b97e1,0x17e102dcbf0815e5fd,0xfc23a2fc334217e108,0xbf0868af0822a5fba1,0x1091fc424d17e52e68,0x1368fe4da68bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1660 599 [0xc430c253c0e567cb7,0x3ef34f8e20c31c881c,0xf86f9c9eca1c63ef46,0xe462b11c5c14f048dc,0x607cb3e103c78618,0x6c189283c3920f07e,0x7d1f0e440320c31c84,0x70e50c2071c8c061d4,0xca1fbc3f7b3ecf8618,0x240e59f2fc08618467,0xef30e4c3de61c941cf,0xf46253c18624a8ab3f,0xa062187eab3fef463e,0xc67c30eacf9408e342,0xaf98b1ea18c17b3e18,0x830fdf6beafa51c53d,0xc860bfde08184f4e7,0xe0a23c7f39c18658e5,0x7be8c427a305fe09e8,0x1dc3f543afa9a650d2,0x7c56f78ae58ee11abf,0x5bc2be286d1a0e6b1,0x8ac33c50ce307b80e3,0xc7830c705013d7061f,0x8443af860671d561c9,0x481998e5023e3c31c1,0x8b5a1a3825e01ae639,0xe31289a523950ac4a9,0xbe023b09476395888e,0x10ce445ae033e7c704,0x86197c58b162396059,0x78618e5a2b11c18148,0xaa0fd50ebe2c4e1bc,0x694cc3709801cf6397,0x13da83ffbc1132f822,0xf1c1c25239700c7280,0x24203f861d7de50cbe,0x20691314a7c33d0984,0xa407f09887bcbf01fd,0x925827a1988f42e01e,0xe913b406184f4bd64,0x23980a4c5343978487,0x7a462401862e70afbe,0x38384d7de33f029ef5,0x30ebef28639880e186,0xc08e320218690c67bc,0x818196218639380818,0x213184810c3f02398,0xaa1f9dfbbf103c57c7,0xd573db50c226efddff,0x3e1abc3a0c72d14c44,0x3de11cf6861d7decfb,0xf47de8fe8feff784c8,0xd7de50c3861c4b8971,0xe58c13e382307e0521,0xf0356f7cf55b6799bd,0xde59199f3e1b84cc03,0x8c7de8c7de8c7de8c7,0x63d34c732072234d8,0xccc57c9021338b797e,0xf04b78cf30e683de61,0x3ef4625f09b23c24b0,0xe8fab6ff78587050d6,0x81696f578e6a1a063,0x29888207adbc73616f,0x5787096f181e838e64,0x5e1c73616f0e12deaf,0x1bc80e1c26816f281d,0x24b8f0e6e3c1f880e,0x81e3e8f858801c4da,0x9432872dbc739039c0,0xe0ea5d5e5c3b7875b7,0x3085ca1fa31f0e743d,0xa5e934e98882172dbc,0x7a16fb7972e1972dbc,0x5edf6f4d30c49805c3,0x8e7618233f96de50ca,0x40e7806304d218633f,0xcfc070ec39f0a661cf,0x81d0054846b0cc521,0x471d0c50e842aac3a,0x3008c3a301d14471d1,0x758123a1350384c3a,0x9424c83843a081d003,0x443a48f0e903c3a384,0x61d280c208c43a500e,0x30e960ad557f60c34f,0xc30c2314874c01c3b5,0xcd415826b0c515fd3,0x15874e03a6818c1c80,0x111c750143a78a13b8,0xa60230ea6075211c75,0x15a256a2b4663bb0e,0xb035c774f2b13461d5,0x8c1c88660cd84c7709,0x180951e85491427789,0xc471c9004f4625142f,0xac3aa80e1da3b561cd,0xa14ff8c22b09c2088,0x5c7875615a1d380e9a,0xc8d875801087581e1d,0xbe875901c3c4a09b82,0x6853bddf42e00aa77b,0x3ae8f0eb82b43ad81d,0x50dfd0ebc0250ebc3c,0xdc05c2061bf09bc4be,0x26264e3a784e3a100c,0x1d6c0eb42856502a50,0xaf877cbf2fc475f11a,0x61111d800c4c05cf03,0x26987162c071d88447,0xea3baa2cbe98c97c25,0xac424be53e7c70497,0xef1dad5497e3f222e8,0xfd0eca07641543b180,0x9c01c8d3c30c254bf2,0xb381d980ca152c1ca0,0x87691e1da00c4e0b43,0x417fa1da804a1da87,0x876d0c3b6017f1dac,0x75f03b8061dbc10edc,0x5a1dc4070e2c4897c,0xf082fe5a18683bc772,0x804e3a1877bbc2710e,0x703b30a88ebe23543a,0xbd34e23ba088ee6076,0xe3bb01dd404d7e93ab,0xe0995eaf09c82bc66b,0xc877a03bc861de00ee,0xef62875611c74711,0x40efe077e143be81df,0x800eb8058d02a60162,0x7f78f00077303b401d,0xf1e080e2815e3c0828,0x80058f08078301edf6,0x1404578f0a038ce407,0x181c2730cf840e91e,0x8f883876f0ea23c3a2,0x3c180e3c300e1ea3e,0x8d80e1d9f67ea1c784,0x33fef0fef2e3c380e3,0xc34df7fbcacf8f0e0e,0x2858b03c40a6226a,0x4d4f0c309ef287578f,0x811fdfef09d07bc243,0x81d840eba075711c74,0xc67203c002c77403b4,0xe0f7fbc78a03c480e1,0xe2c04f78f160738038,0xd1c8b28ec59c869a91,0x1743c6889711e30516,0xb5f7870eb3deaf19c8,0x3a4869a13a8f7cc869,0x258049e86702385ca2,0x115f7961c39627808e,0x3de314018140bc805d,0xde39c80e5871c34163,0xf41c78e14c44103d7,0x57871cd85bc3abd5e5,0x14070e13b0b7840eaf,0xd1f0b1c03f87521e1d,0x1e3c0f1407890103c7,0x3190fb6de3c78096f,0xfd34d7ffe43ed089f3,0x3e001d680e5406fa2f,0xc75803a981d280e8c0,0x1d78262b304c4fb150,0x78703c280898ed413,0xea49e9e1031e3c0f16,0xd0c7901ef075aab0c0,0xb8f222b41d4837f151,0x8a557b5a443030845c,0x31e4c07418f242a1d5,0x5a3ca06abdadab071c,0xe585330f2a1318c57b,0x9a650c230f2e0b9761,0x1c7b5acd50d983e30c,0x222d1dc2364771e603,0xe6815a256f7f7ab0f3,0x901c60b98568a1b461,0x2a3d0aa02a8a19c60f,0xce806184f462901861,0x3031e48274e10df561,0x3795de18f362310eb4,0xd9deefc7fa9bc79c15,0x3ce80c377bbc30c934,0xeddeef181d5de9972e,0x23bc23b094763cf088,0xdeb221d6211df93e38,0x2aefac4e3beb451]) (by decide+kernel)
def stopd8_11:=stops 4 [0xa2fca6cd17e7c268bf,0x6e1ff71]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 189 1951 [0x879f7aa1d6a29a671d,0x50ea8a184a4cb97d8e,0x1fa31f657ef0752f55,0x8c2e5b786af2e19718,0x699172ec5c38016fb7,0xdbc30edf6f2a65cbd2,0xf587501045bede303a,0xe50ca5c2b0d2b0e387,0x208ae100410557d432,0xc5a1c08262657abca0,0x786515e113af55d3af,0x5ee008215eafa86af5,0x23d40410115e900411,0xb4728ec586782385d0,0x67bfb363c70e081645,0xf359af1cd175b3430c,0xeb4b2f2db4b9712fd,0xf286c13430dda6d55f,0xaaf2f50ca2bcb9798a,2]) (by decide+kernel)
def stop_d_8:=(((stopd8_0 ++ (stopd8_1 ++ stopd8_2)) ++ (stopd8_3 ++ (stopd8_4 ++ stopd8_5))) ++ ((stopd8_6 ++ (stopd8_7 ++ stopd8_8)) ++ (stopd8_9 ++ (stopd8_10 ++ stopd8_11))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append stopl8_0 (LevelN_append stopl8_1 stopl8_2)) (LevelN_append stopl8_3 (LevelN_append stopl8_4 stopl8_5))) (LevelN_append (LevelN_append stopl8_6 (LevelN_append stopl8_7 stopl8_8)) (LevelN_append stopl8_9 (LevelN_append stopl8_10 stopl8_11))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:443=stop_d_8.length:=by decide+kernel
def stop_d_9:=stops 33 [0xfc7f303f8838fe007e,0x1fc3bc7f803f9e1fc4,0xf15f1fd40ffc07f0eb,0xf107f903f8418fe307,0xff287fd03f881fea0f,0xfd20ff607f0a91fdf0,0xf86a8fe187f4c3fcc1,0x3f9c1fd60ff587f043,0x687f08]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nl:=443) (nx:=stop_x_8) (stoph 2040 188 [0xbd72e76ebd7af5ebd7,0xebd7aa7e53ebd7af5e,0xaf54fca7d7af54faf5,0xe69bf7f9ef54fca7d7,0xef92fb8467b912d59e,0x7c97df25f7c97dd3cb,0xc9c2364becb04f7b7b,0x67d9f67ccd929ee33c,0x2dc92694b7cc4b76cb,0x96f9b96feeb2dd2b61,0xd67decc7318db92cd0,0x6e12dbe631cd663592,0x5b7c96dd3d3eb6f5eb,0x2598e63989166dedf2,0x18e58b6e5f7385334b,0x65b2c9ec9ed96cc42c,0xb9af5b8857373596cd,0x211abef7adbfbfb9c2,0xcd98d46b413d94ec9f,0xafbc4b76cb66398e62,0x7df25f74f2fbe4bee1,0xf32de3b753df25f7c9,0xef939ef9f79e5be7de,0xb3ecfb3e22c97df3ef,0x15b3db315bf0c56964,0xf1e6db35fdeec509c3,0x964f64f6cb16df3ef9,0x6cbe7edb67d96cfb2d,0xbd908d6f6e50dbdb93,0x59b2ef3bce6609ecf9,0x26c3f02d96ae1c86b8,0x3ee122b2dc60665be,0xca40e4a18c6a212b21,0xc96421c94392853ca1,0x81f72872509c0d5812,0x71039287250e4a14f1,0xe08c1b7a84278e0763,0xe42063e8fa2cc33cd,0xb7f72dbe665bb65b35,0x6df25b74f2db9d0db7,0x692df93712df25b7c9,0x4f56df212dc2b2decb,0xe435c2455d3d27ad0,0xb7cb69e5f87cb4b259,0x9486db25eec54f487c,0x962dbe482c1252db7b,0x53cb6ec4d5ac965b25,0x4fcd66b359262cb5bd,0x5bd53ebd7aa7e6b355,0x7c96dc25b7f72dbe66,0xc4b7c96df25b74fb7b,0x4f56df2c9fb2dc227,0xaa7fb3ecd53d3d27ad,0x34926e4461b5ce22cd,0xdabd7f7640db96388c,0xb8583990db67debe46,0xec5b7cb27b27b226da,0xb5bc86dadf3b6d5ff6,0xbdb906cac7db65addb,0xaecd9af5ededf2b6cd,0xc4b76cb57af5d9abd7,0x9e296e49b69f2dcb06,0x55c25bfba74e1875a0,0x425be6df3ef061e7c4,0xd3c25be48830ebdb8,0xfb5336c71296dba52d,0xa1b6f7c90cd6afeec9,0x64f64f684db570b073,0x4c1a5f352260d296f9,0x6c235bb5bb5bb5bb1c,0x70c3aecd5ebd7adbad,0x9996ec1875c30ebb35,0x96df25b7096dfdcb6f,0xd4b755db6f6f92dba7,0xbfa6fde265af2dcce6,0xad04f106d65bd16c25,0xb259f67d9f11653d27,0x98dbb4f7349beff3dc,0x5455ba6edd6abe19ef,0x7c97dd3cbeea736bef,0xb3dca1f7f7c97df25f,0x390359acc731cc6ab2,0x74e7026db42aab4a07,0x21c84093ad4e9cc16a,0x4fcff3f89bc86dc207,0xa68c0fbfbc81b4f09b,0xfb31f663cff3f9f055,0x435c6072103928631c,0x9fc8439287250a7a7d,0x84f7c9436ed03cfe7,0x6a07250e4a1c9429f5,0x6aa12fb9a6d59ee76b,0x9ee109ef54bdbaa2dd,0x59ac9c097df3efef90,0xdbc6dd3990d89c5b9b,0x39f545fcc4bee50e53,0xf76c45d5b9f6639f66,0xe2f8bff1b39e38bab4,0xee50fbfbce5b4f6db4,0x2fd78fa3e88be2ff83,0xbf917ebc731cd788be,0x9ab729ee113fdfe7b8,0x90adaaf8bee73b6bef,0xc213deaa137591baa7,0x97df25f74ff7f7c97d,0x467bd53c27ba76fdec,0xeb6a9fecfb354fca7e,0xca7b78dba7379b138b,0xbef9886218976e254f,0x13e2306dcd6639acc4,0xd4e9cf36a74f560da1,0x574e6d3f06eb5571a2,0xa089fefef142dc5836,0xea9f1cc7354fcc6a39,0xef9ab769ee88b6bf3d,0xef5549bae8dd6abe19,0xf25f74f2fbe4bee109,0x7dfddab49eed1b7dfd,0xacd67d9f67d559afbe,0x9d3dc66da8cb62336d,0xc9e6d5c6eb53a73fda,0x394e9c30fdb69e5f97,0x17adc636e9cee6c6de,0xbf7f78cbf2ffbc5737,0xfe42b6adb1cc7dfdda,0xdc431cc6218798cbf2,0x97e5faf2f861e43154,0xdf36f53de5f97cb371,0x2fbd7afbe4253debd7,0x89eed537dfdf25f74f,0xaaf8bee86b567ba4ed,0xe27bca6cbe0c3225b5,0xf1b41879f061e7d555,0xdba7411b1cb7adca46,0xd6e2d8b4a371ca7b78,0xaf577a76e39886218b,0xe384d038054709a5f7,0xe49353bbdde5b34e38,0x177bbd7b7ee11dc9b4,0x6bf7f72edc7dfdd237,0xf977e6398e62ef77e6,0x39cd4d1a9e5f8e735d,0xe4fa6a0ed459a94352,0x684ed6dbe6bdbe4f16,0x4db6a9e6934d3684e5,0xbe6bfbe79b7edb249a,0xe5b61c4d877b745bcf,0xa56d63754f7ada7ca6,0x5ebd7ae10d53fab2ed,0xd0354fc8721ae1189f,0xe103ee50e4a1c9436e,0xa84227c40e4a1c9429,0x7c57b6a9e7334a119e,0xd1f553ecb65097c47b,0x47faa7d4390a78c0c7,0x69c47f541a911febdc,0x18dca2cd48da993544,0x85086a12db7cd7b7ca,0x6abd5e6e34ed69f0d0,0x48f692cd2b9a5b34d3,0xf6f06f35fdf35ebfbe,0xeeb7a1bd2d84826848,0xb6edc56e6374db57ab,0x6bd55e89bcbcedaeb9,0x4ab6157abce3675b28,0xafcabf210a57dff908,0xf9d8d39eb81595b102,0xc873ef06198cdf33ec,0xf459f67c27b21b7081,0x2d58c0e4207de310c3,0x853c2072167c30f250,0xbe52568671f3685f36,0xe4816875fdc3af6e1d,0xf7af6c347f24df7ffb,0xfb6ae4d88fdb4a1af5,0xa9cb5466aaad59da71,0x7dfef3e5a85b421499,0x4a4695ad0c334da78b,0xb7a1bf7fbf937f5b08,0xf87dfef58dc36c30f0,0xda07de1875ea128df7,0xbc607dca1c9439286d,0xaecda8147f087212d,0xfb79fada852a684f1c,0x5a5097c5cb7c6bb7d6,0x83618fa3e8dbedfe20,0xe434db7e6df94ad605,0x6adad490d35776a797,0x5246a56d4fdaa6355b,0x9af6f9439b9445a8eb,0x697ed355a6eb6a9f6f,0x487692ed27da57b4b8,0x5baa7900dcfbe6bfbe,0x8731dbcb7fdd6f537c,0xb28d9f6d2b754f0e6b,0xfe9e9f3fe713f29e41,0x1d7b70edf28db43398,0x339b0fdf244b43afee,0x31fea9f3fe9f5c2187,0x6ae6d615b5c7f089f1,0x5356a78d50daabb564,0xd32da1867836a9e94b,0x754f269a5534b26984,0x186b9baa7e16c30ffb,0x113e7fd3ccb6]) stop_cfg stop_l_8 stop_n_8 rfl (by decide+kernel)
def stop_x_9:=toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:33=stop_d_9.length:=rfl
def stop_d_10:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=33) (nx:=stop_x_9) (stoph 30 188 [0x5ebd7ae72e379896db,0x9e9f5ebd7af5d3d3f3,0xca7d7af5d3d3ebd7ae,79]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 67497711693201408
def wit : Circuit := ⟨[⟨.and,[0,4]⟩,⟨.and,[5,4]⟩,⟨.and,[6,2]⟩,⟨.or,[3,2]⟩,⟨.and,[6,9]⟩,⟨.and,[3,7]⟩,⟨.not,[9]⟩,⟨.or,[10,5]⟩,⟨.or,[12,1]⟩,⟨.not,[11]⟩,⟨.or,[14,8]⟩,⟨.and,[15,16]⟩,⟨.and,[13,17]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 36) (p2 := 38) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127515__k13

theorem PEqualNP.Outside.V_meta_127515__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67497711693201408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67497711693201408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127515__k13.upper, PEqualNP.Outside.V_meta_127515__k13.lower⟩
