import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128094__k13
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
abbrev LA:=@LevelN_append
def g_bank:List (List Nat):=toC16 [0xffff000000000000,0xff000000ff000000,0xffff0000,0xaaaa0000aaaa0000,0xaaaaaaaaaaaa,0xaaaa0000aaaa,0xf000f000f000f00,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf0f00000f0f0000,0xff000000ff00,0xfffff0f0f0f0f0f0,0xff00ff0000000000,0xcccc0000cccc,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0,0xff000000ff0000,0xaaaaaa00aaaaaa,0x22aa22aa22aa22aa,0x4444cccc4444cccc,0xf0f0fff0f0f0fff0,0xff00ff000000ff00,0xcccc0000cccc0000,0xccc0ccc0ccc0ccc0,0xaa000000aa000000,0xff0000ffff0000,0xfffff0f0fffff0f0,0xaaaaaaaa,0x2222222222222222,0xc0c0c0c0c0c0c0c,0xeeeecccceeeecccc,0xf0f00000f0f00000,0xff00ff00ff00,0xcccccccccccc,0xffff0000f0f00000,0xffffcccccccccccc,0xffffccccffffcccc,0xff005500ff005500,0xfff0fff0f0f0f0f0,0xa0aaaaa0a0aaaaa,0xf0f0f0f0f0f0,0xff00ff000f000f00,0xaa00aa00aa00aa,0xf0ff0000f0ff0000,0xfff0f0f0fff0f0f0,0xf0f0f0f0,0xff00ff00000000,0xff000000ffff0000,0x2a2a2a2a2a2a2a2a,0xf0000000f000000,0x3333000033330000,0xc0c0c0c0c0c0c0c0,0xff00ff00cc00cc00,0xffffffff0000aaaa,0xfff0fff0f0f0fff0,0xffff00ff00000000,0xaaaa0a0aaaaa,0xffff555500000000,0xa0a0a0a0a0a0a0a0,0x8888888888888888,0xfff00000fff00000,0xff00ff00,0xff00cc00ff00cc00,0xf000f000f000f000,0x5500ff005500ff00,0xaaaa0000,0xff003300ff003300,0x55ff000055ff0000,0xffffffff0000ff00,0x33ff000033ff0000,0x3300330033003300,0xcccccccc,0xffffffff0000cccc,0xf0f00000f0f0,0xfaf0faf0faf0faf0,0xa0a0a0a0a0a,0xaaaa00aaaaaa00aa,0xfffff0f0,0xfcfcfcfcfcfcfcfc,0xf0f000f0f0f000f0,0xa0a00000a0a0000,0xffffff00ffffff00,0xcccccc00cccccc,0xff00f000ff00f000,0xa000a000a000a00,0xcc00cc00cc00cc,0xff000f00ff000f00,0xcc00cccccc00cccc,0xffff00000f0f0000,0xf0f0000,0xfcf0fcf0fcf0fcf0,0xc0ccccc0c0ccccc,0xff00cc00cc00cc00,0x222a222a222a222a,0xff000000,0xaaaa2222aaaa2222,0xff00ff005500ff00,0xff00ff0055005500,0x44cccccc44cccccc,0xffffff000000ff00,0xcc000000cc000000,0xffff00000000,0xffffffffcccccccc,0xf000ff00f000ff00,0x3f3f00003f3f0000,0xf0f0f0f00000000,0xffff000033330000,0x3030303030303030,0xaa00aaaaaa00aaaa,0xffff000055550000,0xff0000000f000000,0xaa000000aa00,0xf00ff000f00ff00,0xaaaaaaaa0000aaaa,0xffff333300000000,0xaaaaaaaa00000000,0x3300ff003300ff00,0xff550000ff550000,0xffffc0c0ffffc0c0,0xfffff0f000000000,0xfafaf0f0fafaf0f0,0xf0f0c0c0f0f0c0c,0xff00000000000000,0xfcfc0000fcfc0000,0xffffaaaaaaaaaaaa,0xffffffffffff0000,0xffffcc00cc00cc00,0x22aaaaaa22aaaaaa,0xaaa0aaa0aaa0aaa0,0xa0aaa0aaa0aaa0aa,0xaa00aaaaaaaaaa,0xffffff00ff00ff00,0xffffcc00ffffcc00,0x2222aaaa2222aaaa,0xffffffffff000000,0xffccccccffcccccc,0xf0f0fafaf0f0fafa,0xffffffff0000f0f0,0xff000000cc000000,0xff000033ff0000,0xff000f000f000f00,0xff00ff00ff000000,0xffffcccc,0xf0f0c0c0f0f0c0c0,0xffff0000cccc0000,0xc000c000c000c00,0xffff0000ff000000,0xff00ff000c000c00,0xccccffffcccc,0xff00550055005500,0x3f003f003f003f00,0xeecccccceecccccc,0xdd00dd00dd00dd00,0xeeaaeeaaeeaaeeaa,0x888888888888,0xaaaaaaaaaaaaaa,0xc0c0ccccc0c0cccc,0xfcfcccccfcfccccc,0xa0a0aaaaa0a0aaaa,0xffffff00000000,0xf0000000f0000000,0xf0f0f0f000000000,0xf0f0f000f0f0f0,0xff00ff000000aa00,0xf0fff0f0f0fff0f0,0xf0f0fcfcf0f0fcfc,0xf000f0f0f0f0f0,0xcc00ff00cc00ff00,0xf000f000f000f0,0xf5ff0000f5ff0000,0xcccc0c0ccccc,0xaaaaa0a0aaaaa0a0,0xaaaa000000000000,0xffffffffcc00cc00,0xfffff5f5f0f0f0f0,0xaa00aaaaaa00aa,0xff0000aaff0000,0xff000000ff00ff00,0xffffff0000000000,0xff00ff00f000f000,0xf5f50000f5f50000,0xeeeaeeeaeeeaeeea,0xffffffff0a0a0a0a,0x8800880088008800,0xff00ff00ffffff00,0xccccc0c0ccccc0c0,0xf0f0f0f0fffff0f0,0xc4c4ccccc4c4cccc,0xff00ff0033003300,0xdddd0000dddd0000,0xffff0f00ffff0f00,0xfcfcf0f0fcfcf0f0,0xcccc00cccccc00cc,0x5f005f005f005f00,0x22aa22aa22aa,0xa00aaaa0a00aaaa,0xfcfc0000fcfc,0xffffffffff00ff00,0xfc00fc00fc00fc00,0xfffffff0f0f0fff0,0xff000c000c000c00,0xffff2222ffff2222,0xaaaaaa22aaaaaa,0xfff00000fff0000,0xaa00aa000000aa00,0xcccccccc00000000,0xffffffff0a000a00,0xc00cccc0c00cccc,0xffff0f000f000f00,0xffff0000ffff00,0xcccc4444cccc4444,0xc0ccc0ccc0ccc0cc,0xaaa0aaa0aaa0aaa,0xfffffffff0f00000,0xffff0a000a000a00,0xaaaaa000aaaaa,0xaaaaaaa0aaaaaaa,0xf0f0faf0f0f0faf0,0xff00ff000000cc00,0xff00ff0000000f00,0xcccccccc4444cccc,0xc0c00000c0c0000,0xff330000ff330000,0xaa000000aa0000,0xaa0000aaaa0000,0xaa22aa22aa22aa,0xffffcccc0000cccc,0xcccccccceeeecccc,0xfff0fff0f0f0faf0,0xa2aaa2aaa2aaa2aa,0xa00aa000a00aa00,0xfff00000fff0,0xf0f0f000f0f0f00,0xccff0000ccff0000,0xf3f3f3f3f0f0f0f0,0xff00ffaa0000aaaa,0xffffaa00ffffaa00,0xfaf0f0f0faf0f0f0,0xfafaf0f0f0f0f0f0,0xaa00ff00ff00,0xffffffff0c0c0c0c,0x3300000033000000,0xf0ff0f00f0ff0f0,0xffff0000ffffcccc,0xffffffffaaaa0000,0xfff0fff0fcf0fcf0,0x333f0000333f0000,0xffff0a0a0a0a0a0a,0xfff0f0f0f0f0f0f0,0xffff0000cc000000,0xaa00aa000a000a00,0xf000f0f0f000f0,0xa0a0a0a,0xffffffffaa00aa00,0xfffff0f00000f0f0,0xffaaff00ffaaff00,0xffff000000ff0000,0xcf00cf00cf00cf00,0xffffffff0f000f00,0xf500f500f500f500,0xccccccc0ccccccc,0xf0f050f0f0f050f0,0xffffffff0000aa00,0xffffffff0000,0x8888000088880000,0xf0fff0fff0f0f0f0,0xf0fcf0fcf0fcf0fc,0xa0a000a0a0a000a,0x44cc44cc44cc44cc,0xaa000000aaaa0000,0xf0f0f0f0fafafafa,0xcc00eeaaeeaaeeaa,0xffffccc0ffffccc0,0xffff0000f5f50000,0xff0000f0ff0000,0xffffaa00aa00aa00,0xaaaaffffaaaa,0xffff0c000c000c00,0xffff0c0c0c0c0c0c,0xffff00000f000000,0xaa00aa00aa00,0xf5fff5ff00000000,0xaa002200aa002200,0xffff0f0f00000000,0x2a002a002a002a00,0xaaa00000aaa00000,0xff0f0000ff0f0000,0xaa00aa00aaaaaaaa,0xf000c000f000c00,0xf3f0f3f0f3f0f3f0,0xaaaaaa00aaaaaa00,0x3333333300000000,0xaaaa0a0aaaaa0a0a,0xeee0ccc0eee0ccc0,0xfff0fff00000fff0,0xffff0a00ffff0a00,0xffff00000a0a0000,0xfaf0faf0f0f0faf0,0xff00ff00ffaaff00,0xff00ffaaff00ffaa,0xff00000055000000,0xaa00aaaa0000aaaa,0xff00f0fffff0f0,0xfff00000f0f00000,0xf0faf0faf0faf0fa,0x5f5f00005f5f0000,0xa0000000a000000,0xfcffccccfcffcccc,0xf000f000f00,0xaa00aa00,0xaa00aa0000000000,0xaaaaaaaa0a0a0a0a,0xffffffff0f0f0000,0xffff00000a000000,0xa0aaaaaaa0aaaaaa,0xffff0000aa000000,0xff000000ffaaaaaa,0xcccc444444444444,0xff00330033003300,0xc0c0c0c0c0c,0xffffffffccc0ccc0,0xff00f000f000f000,0xff00ff00cc00ff00,0xf500ff00f500ff00,0xf0f05050f0f05050,0xffff55ff00000000,0x55ff55ff00000000,0xaaaa00aaaaaa,0xff00ffccff00ffcc,0xcccccccccccccc,0xff00ff00fff0fff0,0xa0a00000a0a00000,0x33ff33ff00000000,0xfff0fcf0fff0fcf0,0xcccc0000,0xfff00000fcf00000,0x55ffaa0055ffaa00,0xffff00000c0c0000,0xfff0ccc0fff0ccc0,0xff00ff003300ff00,0xf00000f0f0000,0xff00ffffff00,0xff00ff00f000ff00,0xffff00ccffff00cc,0xff00fff0ff00fff0,0xf000f00ff00ff00,0xf0f0fafafafafafa,0xfff0f5f0fff0f5f0,0xf0f0fffff0f0f0f0,0xffc0c0c0ffc0c0c0,0xcfcf0000cfcf0000,0xcc00cc00ffffcc00,0xcccccccc0000cccc,0xcc00cccccccccc,0xf0000000f00,0xfffffffff0f0fff0,0xf000f00,0xaa00aaaaaaaa,0xfff0fcf0fcf0fcf0,0xf3f0fff0f3f0fff0,0xfcf00000fcf00000,0xff0fff00ff0fff0,0xff00fff0fff0fff0,0xff00aaaaff00aaaa,0xffffaaaa0000aaaa,0x2a2a2a2a2a2a,0x22aa22aa,0xff00dd00dd00dd00,0xaaaa22aaaaaa,0xaaaaa0a0aaaaa,0xf0005000f000500,0x3f0000003f000000,0x20a020a020a020a,0xaa22aa22aa22aa22,0xa0a0a000a0a0a,0xf0fafafaf0fafafa,0xaaaaaa0000aaaa,0xfaf00000faf00000,0xaa000a00aa000a00,0xffff0000f0f0,0xff000000fff0f0f0,0xffffffff00f0f0f0,0xaa00aa00ffffaa00,0xa2a2a2a2a2a2a2a2,0xf5f0fff0f5f0fff0,0x5555ffff00000000,0xffffffff00f000f0,0xaaaa00000a0a0000,0xbb003300bb003300,0xff00ccccff00cccc,0xccccccccffffcccc,0xffffffff33003300,0xf0f0f0f0c0c0c0c,0xf000f000c000c00,0xff00ff000f00ff00,0xf000f0000000f00,0xf0f0c0c0c0c0c0c0,0x55ff0000ffff0000,0xee44ccccee44cccc,0xcccceeeecccc,0x22aa000022aa0000,0x3333cccc3333cccc,0xfff0fff0f0f0fcf0,0xffffff00cccccc,0xffffffff0a0aaaaa,0x33cccccc33cccccc,0xf0f0f000f0,0xffffffffa0a0a0a0,0xcececccccececccc,0xfff05550fff05550,0xaaaa22aaaaaa22aa,0xf0f0f0f0f0f0f0,0xaaaaaaaa22222222,0x5050f0f0f0f0f0f0,0xaa0a0000aa0a0000,0xff0fff0f00000000,0xaaaa0000aa000000,0x8888cccccccc,0xa0a0a0a0aaaaaaaa,0xff00ffcc0000cccc,0x222222222222,0xffffcccc00000000,0xf0f00000,0xff00ff000f000000,0xaaa0a0a0aaa0a0a0,0xaaaa0a0a0a0a0a0a,0xff00f000ff00f0,0xf0f0fffff0f0,0xaaaa0000aaaaaaaa,0xa0aaa0a0a0aaa0a,0xeeeaccc0eeeaccc0,0xc0c8c8c0c0c8c8c,0xffffffffaa000000,0xa000a0f0f000a,0xff00ff00aa000000,0xaa00aa00aaaaaa00,0xaa0a0a0aaa0a0a0a,0xff0000aaffaaaa,0xffff00000c000000,0xf0f0ccccf0f0cccc,0xffcccc00ffcccc,0xc0c0f0f0c0c,0xcc00ff00cc00,0xff00fc00fc00fc00,0xffff0000fcfc0000,0xf0fff0f0fffff0f0,0xff0f0f00ff0f0f0,0xff00f500f500f500,0x22222a2a2a2a2a2a,0x808080808080808,0xff00000033000000,0xffffffff22222222,0xff0000ccff0000,0xc4c4c4c4c4c4c4c4,0xa00ff000a00ff00,0xa000a0a0a0a0a,0xffffc0c0c0c0c0c0,0xff000000f0000000,0xffff00fff0f000f0,0xa000a000a000a000,0xaa000000,0xff000000ff00cc00,0xffffff00ffff0000,0xff0f0f0f00000000,0xaa00aa00aaaaaa,0xaa00aaffff00aa,0xffffff00,0xffaaff0000aaaa,0xa0a0f0f0f0f0,0xa0a0a0aaaaaaaaa,0xff00aaaaffaa,0xffffffffc0c0c0c0,0xfcfcfcfc,0xf300f300f300f300,0xf3f30000f3f30000,0xffffffff30303030,0xc0c0f0f0f0f0,0xcc00cc00cccccccc,0xff00ff00cc00cc,0xfffffffff000f000,0xf0f0f0f0f0f0000,0x3330333033303330,0xf000f00ffff0f00,0xccffccccccffcccc,0xaaaaa0a0a0a0a0a0,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaaaa0000,0xaaaaaa00aa,0xcccccc00cccccc00,0xa0a00000a0a,0xffccffccffccffcc,0xffffffffcccc0000,0xfcccfcccfcccfccc,0xccc0ccc0ccc0ccc,0x4c4c4c4c4c4c4c4c,0xfff0f0f0fff0,0xeeee2222eeee2222,0xffffa0a0a0a0a0a0,0xff00ff000a000a00,0xf00af000f00af00,0x44eecccc44eecccc,0xeeaacc00eeaacc00,0x5550fff05550fff0,0xa0a0f0f0a0a,0x22aa000022aa,0xf0fff000f0fff0,0xff00770077007700,0xaa000a000a000a00,0xff00000fff0000,0x77ff000077ff0000,0xf2f2f2f2f2f2f2f2,0xff002200ff002200,0xa000a000a000a,0xffffddddcccccccc,0xf00afaa0f00afaa,0xffff0f0000000000,0xff0000000f00,0x50f050f050f050f0,0xfaf0faf0f0f0f0f0,0x5500ff00ff00ff00,0xaa00aa00aa000000,0xfff5f0f0fff5f0f0,0xfa00f000fa00f000,0xa0aa0000a0aa0000,0xff00ff000000aa,0xfffff0f0f5f5f0f0,0x22222222aaaaaaaa,0xffffffff00aaaaaa,0xffffffff0c000c00,0xf300ff00f300ff00,0x22aa22aa00000000,0xfffff3f3f0f0f0f0,0xf0f0c0c0c0c0c0c,0xffff0000cccc,0xffffff00ffffcc00,0xc0c0c0c0f0f0f0f0,0xaa0aaa0aaa0aaa0a,0xfffff0f0fff0f0f0,0xffcccccccccccccc,0xffffccccfcfccccc,0xf0000000f0000,0xa0a0a0a0a0a0,0xaaaaaaaa0000aa00,0xccccc0c0c0c0c0c0,0xcccc0000cccccccc,0xf0f0000ffff0000,0x5050f0f05050f0f0,0xffcc0000ffcc0000,0xf3f3f0f0f3f3f0f0,0xffffffff33330000,0x300030003000300,0xcfcfcccccfcfcccc,0x55ff50f055ff50f0,0xffffa0a0ffffa0a0,0xff00c0ffffc0c0,0xa2aaa2aaa2aa,0xfffffcf0fcf0fcf0,0xffff0000ccc00000,0xffffcccc0c0ccccc,0xa0a2a2a2a2a2a2a,0xa000a00ffff0a00,0xc0c0eaeac0c0eaea,0xfdf50000fdf50000,0xee00ccccee00cccc,0xff00ff004400cc00,0x44ffcccc44ffcccc,0xffffcccc4444cccc,0xeeeccccceeeccccc,0xffff00f000f000f0,0xff55000055550000,0x8888cccc8888,0x33ff00cc33ff00cc,0xff00ccffffcccc,0xffcccc00cccccc,0xc000c0f0f000c,0xc0c0e0e0e0e0e0e,0xcccc0000eeee0000,0xffc0ccc0ffc0ccc0,0xf00000f0f00000,0x444ccccc444ccccc,0xf0c0c0c0f0c0c0c,0xf0ff0000ffff0000,0xff00f0f0fff0f0f0,0xa0aaa2aaa2aaa2aa,0xf5ff55ff00000000,0xaaaaaa0aaaaaaa,0xcccccccc44cccccc,0xfff000f0f0f000f0,0xff000000ff000f00,0xa00aaaa0a0aaaaa,0xcc00cccc4400cccc,0xffff000077770000,0xfdf0fdf0fdf0fdf0,0xffa0a0a0ffa0a0a0,0x3f0033003f003300,0xa000a000a00,0xfff50000fff50000,0xaaaaa0a0aaaa,0xff000f00ff00,0xff0000f0fff0f0,0xf0ff0000f0f00000,0xffffaa00,0x5f00ff005f00ff00,0xaaaaaaaa00aaaaaa,0xaa00eeccaa00eecc,0xff000000ff00f000,0xff00ffffff000000,0xf0500000f050000,0xaa222222aa222222,0xaa000000ff00ff00,0xaaaa0000a0a00000,0xff44ffccff44ffcc,0xffffffff4444cccc,0x2a2a00002a2a0000,0xaaa00000aaa0000,0xffff5555ff005500,0xff00ff00ffaaffaa,0xaa000000aaaaaaaa,0xaaaaaa,0xaaaa00aa,0xf3ff0000f3ff0000,0xff303030ff303030,0x2200aa002200aa00,0xc0c0c0c0f0f0c0c0,0xf0c0f0c0f0c0f0c,0xcc00ccffff00cc,0xff00ff00cc000000,0xf0f00000c0c0000,0xff00ffffcc00cccc,0xcccceeeeeeeeeeee,0xfffffcfcfcfcfcfc,0xaaaa8888aaaa,0xff000000cc00,0xc000c000f000f00,0xcc00cc00ff00ff00,0xcfcccfcccfcccfcc,0xaaaa0a00aaaa0a00,0xffffffff00000f00,0xf000f0000000000,0xfcf0f0f0fcf0f0f0,0xf000c000c000c00,0xfff0f0f0fffff0f0,0xf0f000000000000,0xf0000000f0f0000,0xaaa00aa0aaa00aa,0xfff0fff0fff0f0f0,0xff00cc00cc00cc,0xffffff00f0f0f0,0xaa00aaa0aaa0aa,0xf0f00000ffff0000,0xffffffff000000,0xcc00cc00ff00cc00,0xf000f00ff000f00,0xaaaaaa000000aa00,0xcc000000cc00,0xffff0000fffff0f0,0xcc44cc44cc44cc44,0xf4f4fcfcf4f4fcfc,0xffff0000ffffaaaa,0xfafafafaf0f0f0f0,0xc0c00000c0c,0xff00cc00ff00cc,0xf0f0f0f0fcfcfcfc,0x33330000,0xcccc0c0ccccc0c0c,0xf0f0f0f00000f0f0,0xaaaa222222222222,0xf0f0fcfcfcfcfcfc,0xeeea0e0aeeea,0xaaa2aaa2aaa2aa,0xff0000000f0f0000,0xfff0fff000f0fff0,0xffff880088008800,0xf00aaaa0f00aaaa,0xaaaaaaa0aaaaaa,0xaa00aaaa0a00aaaa,0xffffffff0a000000,0xff000a000a000a00,0xff00ff004400cc,0xbbb03330bbb03330,0xff0055000f000500,0xff00aa000000aa00,0xfaf0fff0f0f0fff0,0xff0000000c000000,0xff0000f3ff0000,0xeeaaeeaaeeaa,0xffffeeaaeeaaeeaa,0x33ffcccc33ffcccc,0xff00cc000000cc00,0x88888800888888,0xff00fff0f0f0f0,0xffffaaaa0a0aaaaa,0xccccfcfccccc,0xff000f0000000f00,0xa0a0aaaaaaaaaaaa,0xaa000a00aa00,0xff005500f5005500,0xffff00f0f0f000f0,0xffff0000aaaa0000,0x80808080808,0xff222222ff222222,0xdd000000dd000000,0xcc444444cc444444,0xffff222222222222,0x5f0000005f000000,0x3b003b003b003b00,0xccc4ccc4ccc4ccc4,0xff00ff00f500f500,0xffff5555f0f05050,0xa020a020a020a02,0xa0a02020a0a0202,0xfffff000f000f000,0xff0a0a0aff0a0a0a,0xf00ffff0f000f00,0xa000a0a0a000a0a,0xff0fff000f0f0000,0xff00f000ff00,0xff00f0f0fff0,0xf0505050f0505050,0xa0a0a000a0a0a00,0xa0aff0a0a0aff0a,0xf0f0f000f000f00,0xffff8800ffff8800,0xffffaa0000000000,0x50f050f0f0f0f0f0,0xffffaa00ffff0000,0xaa00000000000000,0x55ffffff00000000,0xf5fff0f0f5fff0f0,0xff00c000ff00c000,0xaa00a000aa00a000,0xfff0f000fff0f0,0xaaccee00aaccee,0xff55f050ff55f050,0xe4e4cccce4e4cccc,0xf0a0f000f0a0f00,0xffaaff0000000000,0xaf000f00af000f00,0x4c4ccccc4c4ccccc,0x4444cccccccccccc,0xff0f000000000000,0xcc44cccc4444cccc,0x44cccccc4444cccc,0xcc00cc88cc00cc88,0xffffff55ff00ff00,0xf0005000f0005000,0xf0a0f000f0a0f0,0xcc00eeaacc00eeaa,0xaa00aa0aaa0aaa,0x55ff000055550000,0xaa00ff000000ff00,0xfff0fff0f5f0f5f0,0xffffff00ffff5500,0xcccc8888cccc,0xff00aa00ff00,0x8800aaaa8800aaaa,0xff55555500000000,0xc0ffc0c0c0ffc0c0,0xc0c0ffc0c0c0ffc0,0xff000300ff000300,0xfcfcfcfcfcfc,0xfffff0f0fcfcf0f0,0xcf000000cf000000,0xffffcc0000000000,0xffffcc00,0xf0f0fcf0f0f0fcf0,0xaaaaaaaa22aa22aa,0xccffccccffffcccc,0xcc00cccc0000cccc,0xffccccccffffcccc,0xcccccc0000cccc,0x22aa22aaaaaa22aa,0xfcf0fcf0f0f0fcf0,0xf0c00000f0c0000,0xffff330033003300,0xf000c000f000c,0xffffcc00ff00cc00,0xaa00aa88aa00aa88,0x5500dd005500dd00,0xaa88aa00aa88aa,0xfff0f3f0fff0f3f0,0xfff03330fff03330,0xff000000ff003300,0xff000000ffcccccc,0xaaa0aaa0aaa,0xf000000,0xaaaa000aaaaa000a,0xf0fcfcfcf0fcfcfc,0xffffffff0f000000,0xf0f0f0f0f000000,0xccc00000ccc00000,0xfffcccccfffccccc,0xccccc000ccccc,0x3330000033300000,0xaaa0aa00aaa0aa,0xffff0300ffff0300,0xfcff0000fcff0000,0x3f3300003f330000,0xffff0f00,0xf000f000f000000,0xffffaaaafafaaaaa,0xaa0aaa00aa0aaa,0xa0aaaaa0a0a,0xff00fff00000f0f0,0xff00f0f0ff00f0f0,0xf0f00000f000000,0xf000f0f00000f0f0,0xf00ff000000ff00,0xaaaaaaaaaa000000,0xfcccccccfccccccc,0xf0f000f00000000,0xffffff0000ffff00,0xc0c0c0c0f0f0c0c,0xaaaaaaaa0a0aaaaa,0xccccccccfcfccccc,0xcccccccc0c0ccccc,0xfffff0fff0f0f0f0,0xf0f0f0f00000f00,0x22aa222222aa2222,0xfff00000f0f0,0xff005f005f005f00,0xccccc4c4c4c4c4c4,0xf0f0000afaf0000,0xfff0f5f0f5f0f5f0,0x88888888,0x8800000088000000,0xffff00ffffff0000,0xffff00f0ffff00f0,0x55550000ffff0000,0xcccccccc44444444,0xc0c0c0c,0xffff3030ffff3030,0xcc00cc00,0xcc00cc000000cc00,0xffff3300ffff3300,0xcccc0000ffff0000,0xfcfcfcfcf0f0f0f0,0xfffff000fffff000,0xcc0ccc0ccc0ccc0c,0xf0fff0ff00000000,0xccccccccc0c0c0c0,0xcccccccc0c0c0c0c,0xcccccccccccc0000,0xccccffccccccffcc,0xcc00cccccc00cc,0xfdccfdccfdccfdcc,0xc0c0f0f0c0c0f0f0,0xffff0a0affff0a0a,0xffffaaaaffffaaaa,0xa222a000a222a,0xe000c000e000c00,0x22aa020a22aa,0xff00c0ffffccc0,0xaaaa222aaaaa,0xf0f0faf0faf0faf0,0xff00ff000a00aa00,0xfdf00000fdf00000,0xff00ff000a0a0a0a,0xffff5f5f0a0a0a0a,0xc0eaeaeac0eaeaea,0xc8c8c8c0c8c8c8c,0xfefcccccfefccccc,0xffffaa000a00aa00,0xf0fff0f0f0fff0,0xccccccccc4c4cccc,0xff00ff00f500ff00,0xff00aaaa0000aaaa,0xc0ffc0c0ffffc0c0,0xfff00300fff00300,0xaaaaaaa2aaaaaa,0x888808088888,0x33cc00cc33cc00cc,0xaa22aa00aa22aa,0xffffcc00fcf0cc00,0xc0f0c0c0f0f0c0c0,0xf0c0c0c0f0f0c0c0,0xcccc2222eeee2222,0xf0ffccccf0ffcccc,0x33338888bbbb8888,0xaaaaa020aaaaa,0xffff0033ffcc00,0x222aaaaa222aaaaa,0xfffff0f000f0f0f0,0xa000000ffff0000,0xf0f0ccccc0c0cccc,0xff00ffaa0a0aaaaa,0xff00fff0f000f0,0xaaaaaaffffaaaa,0xfafafaf0f0f0faf0,0xff00ff000f0fff00,0x7700ff007700ff00,0xff00ff0077007700,0x22ff000022ff0000,0xffffdd00dd00dd00,0xffff000022220000,0x2f2f22222f2f2222,0xee22ee22ee22ee22,0xa0ff0000a0ff0000,0xafa0afa0afa0afa0,0x3b3b00003b3b0000,0xf5ff000000000000,0xffff000affff000a,0xaff00000aff0000,0xa0aff000a0aff00,0xfffff0f0fafaf0f0,0xf000f0a0f000f0a,0xa000a000a0a0a0a,0xf0fc0000f0fc0000,0xf0fff000f0fff00,0xffffff00ffff0f00,0xffffff000f0f0f00,0xc4ccccccc4cccccc,0xf5000000f5000000,0xfff50000f5f50000,0x40ccccc040ccccc,0xa0000000a0000000,0x50f0f0f050f0f0f0,0x2a0000002a000000,0xaa0000000a000000,0xffaa0000ffaa00,0xcccc44cccccc,0xaa000000ffff0000,0xeac0eac0eac0eac0,0xd5ff0000d5ff0000,0xaa00aa00eecceecc,0xfaf0aa00faf0aa00,0xaa00faf0aa00faf0,0xfaf0faf0aa00aa00,0xa000a00aa00aa00,0xff00f000ff000000,0xaa00aa00faf0faf0,0x55ff0000f5ff0000,0xaa00ffffaa00aa00,0xaa000000aa00aa00,0xf0fa0000f0fa0000,0xf0500000f0500000,0xa0f0f000a0f0f0,0xc0eac0eac0eac0ea,0xf0fa00aaf0fa00aa,0xaaf0fa00aaf0fa,0xaa00aaf0faf0fa,0xf0a000a0f0a000a,0xf0faf0f0f0faf0f0,0x4444cccceeeecccc,0xfbfbf3f3f0f0f0f0,0x4040c0c0f0f0f0f0,0xffaaff00,0xf4f4ccccf4f4cccc,0xaaaa000000aa0000,0xff44ffcc4444cccc,0x5a5af0f05a5af0f0,0x55aaff0055aaff00,0xffffffff5500ff00,0xffffff005500ff00,0xffffff005555ff00,0xeaeac0c0eaeac0c0,0xaaee00ccaaee00cc,0xaaaa0000eeeecccc,0xaaaa000022220000,0xffff000000f00000,0xffaaff00aaaa0000,0xcceecccceeeecccc,0x4444cccc44cccccc,0xaaaaaa00aaaa,0xeecccccceeeecccc,0xa0a0000,0xff00550000000000,0xffffffffff005500,0xff005500,0xffaaff00000000,0xf0f000005050000,0xff000000ffaa0000,0xcc00cc00eeaaeeaa,0xaaaaff00ffaa,0xaaaacccceeee,0xaaaaf0f0fafa,0x5f5f000055550000,0xcc008888cc008888,0xf0faf0fafafafafa,0xfaf0faf0fafafafa,0xbbbb000033330000,0xfafa0000f0f00000,0xff000000ff00aa00,0x88aaaa0088aaaa,0xffffff0055555500,0x2a2a2a002a2a2a,0x2a002a2a2a002a2a,0x2a002a002a002a,0x2a2a00002a2a,0x80aa80aa80aa80aa,0xc0ff0000c0ff0000,0xaaaa8080aaaa8080,0xffffc0c0f0f0c0c0,0x8080aaaa8080aaaa,0xffc0ffc0c0c0c0c0,0xc0c0eaeaeaeaeaea,0xff00ff0003000300,0x2aaaaaa02aaaaaa,0xa8a8a8a8a8a8,0xcff00000cff0000,0xffff0000f3f30000,0xc0000000c000000,0xf3000000f3000000,0x30ff000030ff0000,0xfc30fc30fc30fc30,0x8a8a8a8a8a8a,0x20a020a020a020a0,0xffff22aaffff22aa,0x2200ff002200ff00,0xff00ff0022002200,0x20a22aa020a22aa,0xffff22aa22aa22aa,0x22aa22aa000022aa,0x20aaaaa020aaaaa,0xff0000ffffcc00,0xaaaa8800aaaa8800,0xffffff0000cc00,0xcccc00cccccc,0xffff000033ff0000,0x880088008800,0xaaaa880088008800,0xaaaa22aa22aa22aa,0xc0f00000c0f0000,0xffff000033000000,0x88aa88aa88aa,0xccccf0f0ccccf0f0,0xaaaa2222aaaa,0xf0ffc0ccf0ffc0cc,0xaa22aaaaaaaaaa,0xfff0fcf0f0f0f0f0,0x8888aaaa8888,0xfff0fff0f0f0f3f0,0xf0003000f000300,0xff00ffcccc00cccc,0xff003300cc000000,0xff0033000f000300,0xffff3333cccc0000,0xff00ff000000cc,0xff00ff0033000000,0xffff3333ff003300,0xffccff0000cccc,0xffffff00cc00ff00,0xfff0fff0ccc0ccc0,0xf0ff0000f3ff0000,0xf0fff0ffc0ccc0cc,0xff00f000cc00c000,0xff00f033ff30f0,0xf0f0fff0f0f0fcf0,0xff000000cc0000,0xaa00aa88aa88aa,0xaaaa0000aaaa8888,0xff0000ccffcccc,0x3f333f330f000f00,0xf0f0c000f0f0c00,0xfffffffff0000000,0xf000f0ffff00f0,0x5f5500005f550000,0xffff0c00ffff0c00,0xf3fff3ff00000000,0xf0ff0f00f0ff0f00,0xfffff0ff00000000,0xffffffff0a00aaaa,0xc0f0c0c0c0f0c0c,0xffffffff0c00cccc,0xffff0f00ffff0000,0xffffff00000f00,0xf3f0f0f0f3f0f0f0,0xf0f0f0f0fff0f0f0,0xaaaa0a000a000a00,0xa0aaa000a0aaa00,0xa00aa000a00aa,0xa0aa00aaa0aa00aa,0xa0aa0a00a0aa0a0,0xfff0ff00f0f00000,0xf0ff00fff0f00000,0xf00f0f00f00f0f0,0xf0f0aaaafafaaaaa,0xf0f0ccccfcfccccc,0xfffff0f00f0f0000,0xff00ff00fffffff0,0xfffff0f0ff00f000,0xff00f000fffff0f0,0x22aaa2aa22aaa2aa,0x5f0055005f005500,0xcccfcccccccfcccc,0xfffffffffff0f0f0,0xaaaa0000aaaa0a0a,0xffffff00f0f0f000,0xff00fffff000f0f0,0xff5500005f550000,0x22aa22aaa2aaa2aa,0xff0000000f0000,0x3f3f000033330000,0xf0fff0f0000ff00,0xaaaa0000aaaa00,0xa0a0a000a0a0a0,0xaaaaaa00000000,0xeeaaaaaaeeaaaaaa,0xffffffffcc000000,0xccc0c0c0ccc0c0c0,0xffffffff00cccccc,0xc0ccccccc0cccccc,0xfff0f0f0,0xf0f00000f0f00,0xaa0000aaaa0000aa,0xf0fffff0f0fffff0,0xaaaaaa00aaaa0000,0xaaaaaa00aa00aa00,0xf000f000f0f0f00,0xf0f0f0000000f00,0xfff0fff0f0f000f0,0xffffffffcc00cccc,0x222a222a2a2a2a2a,0xfffffff0fffff0f0,0xcc0000cccc0000,0x33000033330000,0xff00ff00ffff0000,0xcccccc00cccc,0xcc000000cccc0000,0x3300000033330000,0xf0000000f0f00000,0xf0f0f00000f0f0,0xf0f0f8f8f8f8f8f8,0xc0c0e0e0e0e0e0e0,0xffff0000dddd0000,0xfcfcf4f4f4f4f4f4,0xffff00005f5f0000,0xc0c0c8c8c8c8c8c8,0xfcfcdcdcdcdcdcdc,0xc0c8c8c8c8c8c8c,0xcc88cc88cc88cc,0xff00ff000000,0xff0000000000ff00,0xf0f00003f3f0000,0xaa88aa88aa88aa,0xaa0aaa0aaa0aaa,0x333300003f3f0000,0x888800008888,0xff000a00ff000a00,0xa0a00000a0a0a0a,0xbb330000bb330000,0xfaf00000faf0,0x8800cccc8800cccc,0xaa00aa0022002200,0xfffff0f0ffff0000,0xf0f000a0f0f000a,0xffff00aaffff00aa,0xb0b03030b0b03030,0xbbbb333300000000,0xa0a0000aaaa0000,0xffff0000ff00,0x44444444cccccccc,0xfc000000fc000000,0xfcfcfc00fcfcfc,0xff000c00ff000c00,0xffff303030303030,0xf2faf2faf2faf2fa,0xdd550000dd550000,0x30f030f030f030f0,0xcc00cc00cc00,0xf0f000c0f0f000c,0xff00cc0000000000,0xff33ff00000000,0xff00ff0000003300,0xf0f03030f0f03030,0x33330000ffff0000,0xc0c00000f0f0000,0xcc000000ff000000,0xff333333ff000000,0xff0f0000,0x2a222a222a222a22,0x3333303033333030,0xcc000c00cc000c00,0xff00ff000000f000,0x303000003030000,0x2a2a22222a2a2222,0xff0fff00ff0fff00,0xf0f0ffff00000000,0xf0f0f0f0fff0fff0,0xc0c0c0ccccccccc,0xf000000ff000000,0xfff0f0f0ff000000,0xcc00cc000c000c00,0xc0c0c0c0cccccccc,0xa0a0aaa0a0a0aaa0,0xfffffffff0f000f0,0xfcf0fcfcfcf0fcfc,0xaaa0aaa0a0a0a0a0,0xaaaaaaaaaa00aa00,0xcccccccccc00cc00,0xf0f0f0f0f000f00,0xf0f0505050505050,0xf0f0303030303030,0x3333303030303030,0xcccc0c0c0c0c0c0c,0x8cc08cc08cc08cc,0xf5f5c4c4f5f5c4c4,0xf333f000f333f000,0xcececececececece,0xff0aff0aff0aff0a,0x8a8a8a8a8a8a8a8a,0xaaaa8888aaaa8888,0x2200220022002200,0x22002200220022,0xdcdcdcdcdcdcdcdc,0x3333222233332222,0x5050505050505050,0xff00aeaaaeaaaeaa,0xffff0e0e0e0e0e0e,0xffff00ff0a000000,0xaaaaa0aaaaaa,0xccccc4cccccc,0xfffff0f0faf0f0f0,0xf5f5ccccc4c4cccc,0xffffff000a00ff00,0xff0000000a0a0000,0xff0000f5f50000,0xf00a0a0af00a0a0a,0xffff55ff0a000000,0x5af0f0f05af0f0f0,0x55ffffffaa000000,0x55ffcccc44cccccc,0x55ff0000aa000000,0xfa5f0f00fa5f0f0,0xa000a0f0a000a,0xe4eecccce4eecccc,0xf4ffccccf4ffcccc,0xff00cc004400cc00,0xff00cc004400cc,0xff0a5f00ff0a5f0,0xff0aff00ff0aff0,0xffaaffff005500,0xfff0faf0f0f0faf0,0xff00000000aaaaaa,0xaaaaa2aaaaaa,0xfffff0f0fcf0f0f0,0xffffff000c000c00,0xf3ccccccf3cccccc,0xff0022aaff0022aa,0xff000000ffaa22aa,0xff000022ff22aa,0xcc00eeaace0aeeaa,0xa0a0a2aaa2aaa2aa,0xffff0000fcf00000,0xaaaaa2aaa2aaa2aa,0xf3f0ccc0f3f0ccc0,0xff00ff007700ff00,0xff00cccc3300cccc,0xaa22aaaaaa22aa,0xfff0fcf0f0f0fcf0,0xff00dd005500dd00,0xaaaaa222aaaaa,0xffff0f000c000c00,0xe0aeeea0e0aeeea,0xffffff00c0ccc0,0xeec0ccc0eec0ccc0,0xf0fff00ff0fff0,0xcc0ccc00cc0ccc0,0x330333003303330,0x333ccccc333ccccc,0xf0ff00000f000000,0xf00f00f0ff0f0,0xff0f00f0ff0f0,0xf00f0f00f0ff0f0,0xff005f0055005f00,0xfffffffff0f0f0,0xaa00aaaa0a0aaaaa,0xffffaa000a000a00,0xf05a5a5af05a5a5a,0xff55555500aaaaaa,0xf0fffff0f0f0fff0,0xff000000ff000a00,0xffff00f0ff0f0,0xcc33cccc3333cccc,0xf00ff0f00f0ff0f0,0x33cccccc3333cccc,0xff0f0f00f0ff0f0,0xfff0f0f0f0f0fff0,0xdd00dd00dd00,0xc0ccccc0404cccc,0xff005500ff00,0xfc00fc00fc00,0xff00ff8800008888,0xff00000077000000,0xff000000ff888888,0xfff02220fff02220,0xff0022ffff2222,0xff002200ffff2222,0xff0000ddff0000,0x2f0022002f002200,0xff00a0ffffa0a0,0x3b0000003b000000,0xffc4c4c4ffc4c4c4,0xffffc4c4c4c4c4c4,0xffff0a0000000000,0xf5ff0000,0xa00ffff0a000a00,0xfffff500f500f500,0xff0aff000a0a0000,0xff00ff0a00000a0a,0xfaf0fff0faf0fff0,0xf5ff00ff00000000,0xffff55550a0a0000,0xff0000000a000000,0xffffff000a0a0a,0xffffff000a0a0a00,0xffff00ff0a0a000a,0xff00ffff0a000a0a,0xff0000f5ff0000,0xccccc4c4cccc,0xff00f500ff00,0xff000000f5000000,0xff000a00ff00,0xff000000ff0a0a0a,0xff000a0aff0a,0xf5fd0000f5fd0000,0xff0a0a0a,0xf5ff0000f5f50000,0xa0a0a000a000a00,0x5af05af05af05af0,0xfaf050f0faf050f0,0xa00faf00a00faf0,0xfaf000f0faf000f0,0x55ffffff0000aa00,0xffff55ffaa000000,0x4ccccccc4ccccccc,0xf5ffffff00000000,0x44cccccccccccccc,0xfaf0f0f0f0f0f0f0,0x50f0f0f0f0f0f0f0,0xeac0c0c0eac0c0c0,0x55fff0f055fff0f0,0xaa000000faf0f0f0,0xaa00ffffaa000000,0xffffaa000000aa00,0xd5ffc0c0d5ffc0c0,0x55ff0000f5fff0f0,0x55ff55ffaa00aa00,0xffffff0000aa00,0xffff00ffaa000000,0xeac00000eac00000,0xaa008000aa008000,0xaa000000eecc0000,0x55ff0000ddff0000,0xaa000000aa008800,0x2a0022002a002200,0xfaf00000aa000000,0xaa00a000aa000000,0xaa000000af0f0000,0xaa000000aa000a00,0xaa000000faf00000,0xaa000000aa00a000,0xf0f0a000a000a00,0xfaf0fa00faf0fa,0xffd5c0c0ffd5c0c0,0x3f1500003f150000,0xc8ccccc0c8ccccc,0xffffffff00a0f0f0,0xff550000fff5f0f0,0xff5500000f050000,0xff55c040ff55c040,0xff550000ff55cc44,0xff550000ff55f050,0xf0aa00aaf0aa00aa,0xfaa00aa0faa00aa,0xaa00aaffaa00aa,0xff44ccccff44cccc,0xfa00f0fafaf0f0,0xff55ffffaa000000,0xffaaff005500ff00,0xaaff0000aaff00,0x5500ff00f5f0fff0,0x55ffffff5500ff00,0x5555ffffaaaa0000,0xaaaaff000000ff00,0xff00ffffaa000000,0xea00c000ea00c000,0xaa000000ee00cc00,0x44c4cccc44c4cccc,0xfa00f000aa000000,0xf500ff005500ff00,0xaa000000fa00f000,0x4444ccccc4c4cccc,0x5500ff00f500ff00,0x5500ff0005000f00,0xaaaaf0f0fafaf0f0,0xffc0d5c0ffc0d5c0,0x3f0015003f001500,0xccc8ccc0ccc8ccc,0xffffffff00f0a0f0,0xff0f5f0f00000000,0xff005500fff0f5f0,0xcc88cccccccccc,0xfff0f5f0f0f0f0f0,0xf0a0f0f0f0f0f0,0xffff5500ff005500,0xff005500ffff5500,0xff00550000005500,0xffffff0000aaaa,0xff00ffff0000aaaa,0xfffffffff0f0fafa,0xcc00aaaacc00aaaa,0xfffffafaf0f0fafa,0xaa00ff00aa00,0xf0ff0000faff0000,0xff00ffcc5500ddcc,0xfff00000f5f00000,0xff00f0aaffa0f0,0xccffcccceeffcccc,0xffffcc00dd55cc00,0xff000055550000,0xff00ff00aaaaffaa,0xffd50000ffd50000,0xff00d500ff00d500,0xffffd5d500000000,0xffff2a2a2a2a2a2a,0x7f5500007f550000,0x80aaaaaa80aaaaaa,0x2a00aaaa2a00aaaa,0xaa2aaa00aa2aaa,0xff00c000ffffc0c0,0x7f0055007f005500,0x8080aaaaaaaaaaaa,0x3f00003f3f0000,0x3f0000003f3f0000,0xff00003fff0000,0xaaaa2a2aaaaa,0xaa808080aa808080,0xffc0c0c0ffffc0c0,0x3f3f2a2a2a2a2a2a,0xfffffc00fc00fc00,0xff00fffc0000fcfc,0xfffcff0000fcfc,0xff0000fcff0000,0xc000c00ffff0c00,0xf3f3ccccf3f3cccc,0xff0cff000c0c0000,0xff00ff0c00000c0c,0xffffff000c0c0c,0xffffff000c0c0c00,0xffff00ff0c0c000c,0xff00ffff0c000c0c,0xffffff00ffff0c00,0xff0000000c00,0xccccc0c0cccc,0xff00f300ff00,0xa2aaaaaaa2aaaaaa,0xffffffff0c000000,0xff0030ffff3030,0xaaaa8a8aaaaa,0x2f002f002f002f00,0xf0f020a0f0f020a0,0xf0f020a0f0f020a,0xffff22aa00000000,0xffff22aa,0xffffffff000022aa,0xffffdd5500000000,0xdd550000ffff0000,0xffff0000dd550000,0xfdf5fdf5f0f0f0f0,0x20a020a0f0f0f0f0,0xf2fa22aaf2fa22aa,0x22aa22aa20a020a0,0x22aa22aa020a020a,0x22aaaaaa00000000,0xaaaa22aa00000000,0x8800aaaaaaaaaaaa,0xf3fff0f0f0f0f0f0,0xffff00ffcc000000,0x33ff22aa22aa22aa,0xf0f0c000c000c00,0xc000c000c00,0xa02aaaa0a02aaaa,0xf0c000c0f0c000c,0xfcc00cc0fcc00cc,0xcc00ccffcc00cc,0xff0000ffff3300,0xffffff003300ff00,0xff00ffffcc000000,0x3300ff0003000f00,0x3300cccc3300cccc,0x88880000,0xc0c0000,0xcccc3333cccc,0xf0033000f003300,0xfff0ffc0f0f0c0c0,0xf000c0f0f0c0c,0xffff0c0c0f0f0c0c,0xfff0ccc0f0f0c0c0,0xc0c0f0f0c0c0,0xfafaf2f2f0f0f0f0,0xaaa02220aaa02220,0xaa0022aaaa2222,0xaa002200aaaa2222,0xf0c0f0f0f0f0f0,0xffff3300ff003300,0xff003300ffff3300,0xff00330000003300,0xffffff0000cccc,0xff00ffff0000cccc,0xaa00aa8800008888,0x2222aaaa2222,0xfffffcfcf0f0fcfc,0x202aaaa0a0aaaaa,0xfcf0fff0f0f0fff0,0xfff00000ccc00000,0xfffff000ccccc,0xfff00000fff03330,0xf00ffff0c00cccc,0xff0fff00cf0fcc00,0xf000ff00c000cc00,0xf0ff0000fcff0000,0xff55000077550000,0xaaaaaa88aaaaaa,0xaa00aaaa2200aaaa,0xfff00000fff0ccc0,0xaaaaaa00aa22aa,0xff00550077005500,0xaaaaaaaa22aaaaaa,0xaa000000aa888888,0xf3f3fff3f0f0fff0,0xc0c0ffc0f0f0fff0,0xf3f0fff0f0f0fff0,0x3f3300000f000000,0x3f0033000f000000,0xc0c0ccc0f0f0fff0,0xff0000fffff000,0xaaaa0aaaaaaa,0xffffccc0,0x55f0fff055f0fff0,0x33f0fff033f0fff0,0xaa0a000aaa0a000a,0xc3ccc3ccc3ccc3cc,0xf00ffff0f000000,0xffff0f0000000f00,0xf5ff555500000000,0xfc00cc00fc00cc00,0xf0fff0ff0f000f00,0xffff00ff0f000000,0xa00aaaa0a000a00,0xa0a00aa0a0a00aa,0xfc00ccccfc00cccc,0xa2aa22aaa2aa22aa,0xf00f0000f00f000,0xf00f0000f00f0,0xf0ff0f000000000,0xfcf0ccccfcf0cccc,0xf0faaaa0a0aaaaa,0xf0fcccc0c0ccccc,0xaa00a0aaaaa0a0,0xaa000a0aaa000a0a,0xff000000fffff0f0,0xff0000fffff0f0,0xfffff000ff00f000,0xff00f000fffff000,0xff00f0000000f000,0xaa00aa0a00000a0a,0xa0a0aaaaa0a0,0xfffff0f00f0ff0f0,0xa0af0f00a0af0f0,0xff0f0000ff0f0,0xf0ff0f00000f0f0,0xc3c3ccccc3c3cccc,0xffc0ffccc0c0cccc,0xf00fff00f00fff00,0xffffff00f000ff00,0xf0f0ffff0f0f0000,0xff00ffff0f000000,0xaa0aaa000a0a0000,0xaa0aaa00aaaaaa,0xaaa00aaaaaa00aa,0xcccccc0ccccccc,0xaa000000aa0a0a0a,0xaa000a0aaa0a,0xff0000f0f00000,0xff550000f5550000,0xcccc4444c4c44444,0xaaaaaa000a0a0a,0xaaaaaa000a0a0a00,0xaaaa00aa0a0a000a,0xaa00aaaa0a000a0a,0xaaaaaa00aaaa0a00,0xaaaa00aaaaaaa0aa,0xcc00cccc0c00cccc,0xaaaaaa00aa0aaa,0xff0055005f005500,0xaaaa00aa0aaa00aa,0xaa000000aaa0a0a0,0xaaaaaaf0fafafa,0xa0ff0000aaff0000,0x55ffff0055ffff00,0xff005f00ff005f00,0xffffffff00a0a0a0,0xff5f5f5f00000000,0x888888cccccccc,0xfff5f5f5f0f0f0f0,0xa0a0a0f0f0f0f0,0xaa000000aaaaaa,0x222a2a2a222a2a2a,0xf0f0f0fffff0f0,0xf0ffff00f0ffff00,0xffffffff00ffff00,0xffff00,0xffff000000ff00,0xff0000ffff00,0xaa00aaaaaa000000,0xffffff00f0f0ff00,0xcececccecececcce,0xc4c4ccc4c4c4ccc4,0x2a2a222a2a2a222a,0xcfcfcccfcccccccc,0xc0c0ccc0cccccccc,0xaa00aaaaaa00,0xff00aaaaff00,0xff000f0fff00,0xaa00aaaaffffaaaa,0xaaaaaaaa88008888,0xf0fa0000fafa0000,0xffff000affff0a0a,0xffffccc0ffffc0c0,0x333f00003f3f0000,0xff00ff00fc00fc00,0xfffc0000fcfc0000,0xfffc0000fcfc,0xfffcccccfcfccccc,0xccccc0c0ccccc,0xaaaa000aaaaa0a0a,0xc0f0c0c0f0f0c0c,0xaa0aaaaa0a0aaaaa,0xccfcccccfcfccccc,0xcc0ccccc0c0ccccc,0x2222aaaa22aaaaaa,0xfaf00000fafa0000,0xf0c0c0c0f0f0c0c,0xaaaaaaa0a0aaaaa,0xfcccccccfcfccccc,0xccccccc0c0ccccc,0xaaaaaaaa0000,0xaaaa00000000aaaa,0xf0f0fffffffff0f0,0xf0f0f0f0000,0x33330000bbbb0000,0xf0f00000fafa0000,0xf0f0f0f0fafaf0f0,0xaaaa2a2a2a2a2a2a,0xff003f003f003f00,0xffff00003f3f0000,0xf0f00000fcfc0000,0xa0a8a8a8a8a8a8a,0x555500005f5f0000,0xcccc0000cfcf0000,0xaaaaaaaaa0a0aaaa,0xccccccccc0c0cccc,0xcccc0000fcfc0000,0x222222aa22aa22aa,0x22aa22aa22aaaaaa,0xff00ff00aaaaff00,0xf8f0f8f0f8f0f8f0,0xf8f8f0f0f8f8f0f0,0xf0f0f8f8f0f0f8f8,0xff007700ff007700,0xffffffff00008888,0xd000d000d000d00,0xd0d00000d0d0000,0x22ff22ff00000000,0xf0f02020f0f0202,0xffff2222,0xfdfdf0f0fdfdf0f0,0xddd0ddd0ddd0ddd0,0x2f222f222f222f22,0xddddd0d0ddddd0d0,0xdddddd00dddddd00,0x2222ff222222ff22,0x22ff222222ff2222,0xff22ff2222222222,0x22ff22ff22222222,0x2222ffff22222222,0xff00a000ff00a000,0xffffa0a0,0xa000ff00a000ff00,0xff00ff00a000a000,0xffff0000a0a00000,0xeca0eca0eca0eca0,0xa0eca0eca0eca0ec,0xececa0a0ececa0a0,0xa0a0ececa0a0ecec,0xafafa0a0afafa0a0,0x5f5f5f005f5f5f00,0xa0a0ffa0a0a0ffa0,0xa0ffa0a0a0ffa0a0,0xffa0ffa0a0a0a0a0,0xa0ffa0ffa0a0a0a0,0xa0a0ffffa0a0a0a0,0xffff0a0a,0xfffff5f500000000,0xff00f500ff00f500,0xffffffff00000a0a,0x2020a0a02020a0a,0x880000008800,0xffff44ccffff44cc,0xf4fcf4fcf4fcf4fc,0xc8c0c8c0c8c0c8c0,0x50f0000050f0000,0xc4ccc4ccc4ccc4cc,0xffff50f0ffff50f0,0xaf0f0000af0f0000,0xcccc8800cccc8800,0xf0f0a000f0f0a00,0xcccc44cccccc44cc,0x44cc44cccccccccc,0xffff0000aa00,0xffff000055ff0000,0x88008800cccccccc,0xffff55ffffff0000,0xeeccaa00eeccaa00,0xaf0faa00af0faa00,0xa000aa00a000aa00,0xaa00aa00a000a000,0x55ff55ff50f050f0,0x55ff55ff55ff0000,0xfcf4fcf4fcf4fcf4,0x33bb000033bb0000,0xffff00aa,0xcc440000cc440000,0x88cccc0088cccc,0xffffffffff550000,0xff550000,0xccee00aaccee00aa,0xaa00aacceeccee,0xfaf00aa0faf00aa,0xff55ff55f050f050,0xffaa00aaffaa00aa,0xff55ff55ff550000,0x5000f0005000f00,0xcc44cccccc44cccc,0xa0f000f0a0f000f0,0xaaff00ff00000000,0xf5f5fffff0f0f0f0,0xaa220000aa220000,0xfaaaf000faaaf000,0xaafa00f0aafa00f0,0xafaa0f00afaa0f00,0xfafaf0f0aaaa0000,0x5555ffff5050f0f0,0xaaaa0000fafaf0f0,0xaaaaff00aaaaff00,0x5555ffff5500ff00,0xaaff00ffaaaa0000,0xfcfcf4f4fcfcf4f4,0x3300bb003300bb00,0xf000fa00f000fa00,0xcc004400cc004400,0xcc88cc00cc88cc,0xff00ff00ff005500,0xccaaee00ccaaee,0xf000faaaf000faaa,0xf0aafa00f0aafa,0xf0f0fafa0000aaaa,0xbb00bb0033003300,0xfa00fa00f000f000,0xff00aa00ff000000,0xffaaaaaaff000000,0x55000000ff000000,0xaaaaffaa0000ff00,0xf000f0005000500,0xff000000ffaa,0xcc00cc88cc88cc,0xf0f00000f0f0a0a,0xcc00ccaaeeaaee,0xcccc0000eeeeaaaa,0xccccaaaaeeee,0xfff0fff055505550,0xf000f00afaaafaa,0xfffff0f055555050,0xf0f0000afafaaaa,0x3f0000003f00,0xffffc0c0,0x3f0000003f0000,0xc000ff00c000ff00,0x3f3f000000000000,0xff00ff00c000c000,0xffff0000c0c00000,0xcfcfc0c0cfcfc0c0,0x3f3f3f003f3f3f00,0xc0ffc0ffc0c0c0c0,0xc0c0ffffc0c0c0c0,0xfcfc3030fcfc3030,0x3ff000003ff0000,0x300ff000300ff00,0xffffffff0000fcfc,0xffff000003030000,0xfcfcfc00fcfcfc00,0xfcfc00fcfcfc00fc,0xfc00fcfcfc00fcfc,0xfc00fcfcfcfcfc,0xfc00fc00fcfcfcfc,0xfcfc0000fcfcfcfc,0x5d005d005d005d00,0x5d5d00005d5d0000,0xa2a2aaaaa2a2aaaa,0xffff0c0c,0xaaaaa2a2aaaaa2a2,0xff00f300ff00f300,0xffffffff00000c0c,0xc00ff000c00ff00,0xff00ff00f300f300,0xff0c0c0cff0c0c0c,0xc0c0c000c0c0c,0xff003000ff003000,0xffff3030,0x3000ff003000ff00,0xff00ff0030003000,0xffff000030300000,0xcfcfcf00cfcfcf00,0x3030ff303030ff30,0x30ff303030ff3030,0xff30ff3030303030,0x30ff30ff30303030,0x3030ffff30303030,0xd050d050d050d050,0xffffffff22aa22aa,0xdd55dd5500000000,0xa8a0a8a0a8a0a8a0,0x30f0000030f0000,0xffffffff0000cc00,0xf3fff0f0f3fff0f0,0x33ff000000000000,0x33ff0000,0xfcf0cc00fcf0cc00,0x33ff30f033ff30f0,0xcc00fcf0cc00fcf0,0xcf0fcc00cf0fcc00,0xfcf0fcf0cc00cc00,0x33ff33ff30f030f0,0xcc00cc00fcf0fcf0,0xccffcc00ccffcc00,0x33ff33ff33ff0000,0xcc00ffffcc00cc00,0xffccf0c0ffccf0c0,0xf0c0ffccf0c0ffcc,0xfffcf0f0fffcf0f0,0xf0f0fffcf0f0fffc,0xffffffff0000ffcc,0xfaf2faf2faf2faf2,0x55dd000055dd0000,0xa0a8a0a8a0a8a0a8,0xf0300000f030000,0xaaaa0088aaaa0088,0xffff00cc,0xfff3f0f0fff3f0f0,0xff330000,0xf0fc00ccf0fc00cc,0xff33f030ff33f030,0xccf0fc00ccf0fc,0xfcf00cc0fcf00cc,0xff33ff33f030f030,0xcc00ccf0fcf0fc,0xffcc00ccffcc00cc,0xff33ff33ff330000,0xf0f03000f0f0300,0xffff3300,0xfcfff0f0fcfff0f0,0x3300ffcc3300ffcc,0xccffc0f0ccffc0f0,0x3f0f33003f0f3300,0x3300ffff33003300,0xf2f2fafaf2f2fafa,0xdd005500dd005500,0xa8a8a0a0a8a8a0a0,0xfc00f000fc00f000,0x3000f0003000f00,0x88aa00aa88aa00aa,0xfcccf000fcccf000,0x3330fff03330fff0,0xccfc00f0ccfc00f0,0xcfcc0f00cfcc0f00,0xfcfcf0f0cccc0000,0x3333ffff3030f0f0,0xcccc0000fcfcf0f0,0x3333ff003333ff00,0xccccff00ccccff00,0xffccff00cccc0000,0x3333ffff3300ff00,0xccff00ffcccc0000,0x3333ffff33330000,0xff00cc00ffffcccc,0xff00ff00ffffffcc,0xfafaf2f2fafaf2f2,0xaa002200aa0022,0xaaaa222200000000,0xa0a0a8a8a0a0a8a8,0xf000fc00f000fc00,0xff00330000000000,0xff003300,0xff00ff00ff003300,0xf000fcccf000fccc,0xf0ccfc00f0ccfc,0xf00cfcc0f00cfcc,0xf0f0fcfc0000cccc,0xffff3333f0f03030,0xccccf0f0fcfc,0xc000f000c000f00,0xfcf0fff0fcf0fff0,0x33ff00ff00000000,0xccc0fff0ccc0fff0,0x3f330f003f330f00,0xff33ff0033330000,0x33ff00ff33330000,0xdd00dd0055005500,0xdddd000055550000,0xfc00fc00f000f000,0xfcfc0000f0f00000,0xff00cc00ff000000,0xcc00ff000000ff00,0xffccccccff000000,0x33000000ff000000,0xfffff0f0ccccc0c0,0xf0f0ffffc0c0cccc,0xffffff00cccccc00,0xffff00ffcccc00cc,0xff003300ff00,0xf0f0fffff0f0fcfc,0xf000f0003000300,0xf0f000003030000,0xff000000ffcc0000,0xfff0fff0f3f0f3f0,0xf0f00000f0f0c0c,0xfffff0f0f3f3f0f0,0xff00cc00ff00,0xfff0fff033303330,0xf000f00cfcccfcc,0xfffff0f033333030,0xf0f0000cfcfcccc,0xcc000000,0xcccccc,0xffffff0033333300,0xff00ccccffcc,0xffff0000cccccccc,0xfffff3f3fffff0f0,0xf0f03030f0f0000,0xff003300ff000000,0xfcfcf0f0fffff0f0,0x3300ff000000ff00,0xccccc0c0fffff0f0,0x3f3f33330f0f0000,0x3333ff330000ff00,0xaaaaa000aaaaa000,0xfffff000,0xa000aaaaa000aaaa,0xffff0000f0000000,0xf000fffff000f000,0x8880888088808880,0xaaa00000aaa0,0x555f0000555f0000,0xfffffffffff00000,0xfff00000,0xffffffff0000fff0,0xfff0fff0fff00000,0xaaaa00a0aaaa00a0,0xffff00f0,0xa0aaaa00a0aaaa,0xf00000ffff0000,0xfff00f00fff00f0,0xffffc0ccffffc0cc,0xaaaaa0aaaaaaa0aa,0xffff00000f00,0xffff0000f0ff0000,0xfff0f000fff0f00,0xf0fff0fff0ff0000,0xf0000000f000f00,0xc00cc000c00cc00,0xff00ff00f0000000,0xf0f0ff00f0f0ff00,0xf0f0fffff0f00000,0x55005f0055005f00,0x22222a2a22222a2a,0x33003f0033003f00,0xff00f00000000000,0xff00f000,0xff00ff00ff00f000,0xccc0cc00ccc0cc,0xff000f0000000000,0xfff0ff00000000,0xff00ff000000f0,0xfff0ff0000f0f0,0xff0fff0000000000,0xff0fff00,0xccc0ccccccc0cccc,0xcfcfcccccccccccc,0xc0c0cccccccccccc,0xf0f0fffff000ff00,0xfff00ff0f0f0000,0xaaaaa0a0aaaa0000,0xa0a0aaaa0000aaaa,0xf000ff000000ff00,0xf0f0fff00000ff00,0xffff00ffffff00f0,0xff000000ff0f0000,0xfffff0f0f0f0,0xcc00ccc0ccc0cc,0xaaaa0000aaaaa0a0,0x5f005f0055005500,0x3f003f0033003300,0xff000f00ff000000,0xff0f0f0fff000000,0xf0000000ff000000,0xffcccccc,0xffffffff33000000,0xcc0c0c0ccc0c0c0c,0xcccccccccc000000,0xcccccccc00cccccc,0xcc000000cccccccc,0xf0fffffff0f0f0f0,0xfafafaf0fafafaf0,0x222222aa222222aa,0xfcfcfcf0fcfcfcf0,0xa0a0a0aaa0a0a0aa,0xa0a000a0a0a000a0,0xfafaf0fafafaf0fa,0xaaaa00aa00000000,0x2222aa222222aa22,0xfcfcf0fcfcfcf0fc,0xc0c0ccc0c0c0ccc0,0xfcfcfffcfcfcfffc,0xc0c000c0c0c000c,0x3030333030303330,0xf0f0fff000000000,0xf0f0fff0,0xf0fff0f00000000,0xf0f0f0f0f0f0fff0,0x8800888888008888,0xfaf0fafafaf0fafa,0x30f0303030f03030,0xa0aaa0a0a0aaa0a0,0x88008888888888,0xaa0000aaaa,0xaa22aa2222222222,0xf0fcf0fcfcfcfcfc,0xff33000033330000,0xccc0ccc0c0c0c0c0,0xfffcfffcfcfcfcfc,0xc000c0c0c0c0c,0x3330333030303030,0xf0f0f000f0f0000,0xcccc0000cc000000,0xaaaa0000aaaa00aa,0xf0f0fffff0f0fff0,0xaaaa0000aaaaaa00,0xf0f00000f0f0f00,0xfffff0f0f0fff0f0,0x8800880088888888,0xaa000000aaaa,0x22aa22aa22222222,0xfcf0fcf0fcfcfcfc,0x33ff000033330000,0xa0aaa0aaa0a0a0a0,0xaaaa00aaaaaa0000,0xf0f000f0f0f0000,0xff00ffffff0000,0xc0c0c0c0c0c0,0xccccfcfcfcfcfcfc,0xcccccc00cc00cc00,0xcc00cc00cc000000,0xcc00cc00cccccc,0xff00ff00ff33ff00,0xff00ff00fff0ff00,0xcc00cc00cccccc00,0xccccccccccffcccc,0xcccccccccc00cccc,0xfafaf0f0fafafafa,0x5500ff0055005500,0x2222aaaa22222222,0xfcfcf0f0fcfcfcfc,0x3300ff0033003300,0xa0a0aaaaa0a0a0a0,0xf000ff00f000f000,0xffffffff00aa00aa,0xaaaa,0x55005500ff00ff00,0xffffaaaaffff0000,0xffff0c0cffff0c0c,0xffcc0000ffcc,0xffccffcc,0xffffffff00cc00cc,0x3030f0f03030f0f0,0xffccff00ffccff00,0x3333ffff00000000,0xcccc,0x33003300ff00ff00,0xffffccccffff0000,0xff00ff00ffccffcc,0xffff3333ffff0000,0xfff0fff0,0xfffffffffffff0f0,0xff00ff00f000f0,0xf000f000ff00ff00,0xffff0f0fffff0000,0xff00,0xffffffff00ff0000,0xaaaaaaaa00aa00aa,0xcccccccc00cc00cc,0xffff0000ffffff00,0xff00ff00ff0000,0xff0000]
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
def s0s:=Packed.states g_in2 g_bank 12
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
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
def s1s:=Packed.states g_in3 g_bank 12
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x2e2e2e2e2e2e2e2e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,32]
def s2_QM:List Nat:=[1,16,64,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 12
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0x2efa2efa2efa2efa
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def s3_QM:List Nat:=[1,4,0x100,0x1000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s3s:=Packed.states g_in4 g_bank 12
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 2 [0x40922509a922c]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 3 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
def s3_x_3:=toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3:2=s3_d_3.length:=rfl
def s3_d_4:=s3s 3 [0xc1f0408f921d]
set_option maxHeartbeats 0 in
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nl:=2) (nx:=s3_x_3) (s3h 2 3 [6]) s3_cfg s3_l_3 s3_n_3 rfl (by decide+kernel)
def s3_x_4:=toC16 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4:3=s3_d_4.length:=rfl
def s3_d_5:=s3s 1 [15]
set_option maxHeartbeats 0 in
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nl:=3) (nx:=s3_x_4) (s3h 2 3 [2]) s3_cfg s3_l_4 s3_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T:Nat:=0x2c2c2c2c2c2c2c2c
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32]
def s4_QM:List Nat:=[1,2,16,64,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 31 3 5 32 0x421 0x7fff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 12
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0xaf80af80af80af8
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s5_B s4_B s4_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,16,32,64,0x80,0x200,0x800]
def s5_QM:List Nat:=[1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in4 g_bank 12
def s5h:=Packed.hints s5_code
def s5_d_4:=s5s 1 [15]
set_option maxHeartbeats 0 in
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 1 [0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T:Nat:=0x2eee2eee2eee2eee
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s6_B s2_B s2_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s6_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in4 g_bank 12
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:Nat:=0xaac8aac8aac8aac8
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=fun _ h=>by cases h
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide+kernel)
def s7_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000,0x8000]
def s7_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in4 g_bank 12
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 0 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x8a808a808a808a8
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[8,32,0x80,0x800]
def s8_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in4 g_bank 12
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 0 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0xacacacacacacacac
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,32,0x80]
def s9_QM:List Nat:=[1,2,16,64]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 12
def s9h:=Packed.hints s9_code
def s9_d_2:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_2:LevelN true s9_T 2 s9_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 0 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T:Nat:=0xacaf8c80acaf8c8
def s10_R:List Nat:=[0,1,2,3,4]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff000000ff0000,3,[1,0,2],false):=mkSlice (w:=16) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s10_B s4_B s4_L (by decide+kernel)
theorem s10_s_3:SliceProp true s10_R s10_T (0x2200220022002200,3,[2,4],false):=mkSlice (w:=9) s10_B s0_B s0_L (by decide+kernel)
theorem s10_s_4:SliceProp true s10_R s10_T (0xaa00aa00aa00aa00,4,[1,2,4],false):=mkSlice (w:=9) s10_B s1_B s1_L (by decide+kernel)
theorem s10_s_5:SliceProp true s10_R s10_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_6:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,5,[0,1,2,4],false):=mkSlice (w:=8) s10_B s5_B s5_L (by decide+kernel)
theorem s10_s_7:SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[1,0,4,2],false):=mkSlice (w:=0) s10_B s7_B s7_L (by decide+kernel)
theorem s10_s_8:SliceProp true s10_R s10_T (0x2222222222222222,4,[3,4,2],false):=mkSlice (w:=1) s10_B s4_B s4_L (by decide+kernel)
theorem s10_s_9:SliceProp true s10_R s10_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_10:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,6,[1,3,4,2],false):=mkSlice (w:=1) s10_B s3_B s3_L (by decide+kernel)
theorem s10_s_11:SliceProp true s10_R s10_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_12:SliceProp true s10_R s10_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s10_B s6_B s6_L (by decide+kernel)
theorem s10_s_13:SliceProp true s10_R s10_T (0x5555555555555555,4,[2,1,3,4],false):=mkSlice (w:=0) s10_B s8_B s8_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0xff000000ff0000,3,[1,0,2],false),(0x3300330033003300,4,[0,2,4],false),(0x2200220022002200,3,[2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0x5050505050505050,3,[1,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xff00ff00ff00ff,4,[1,0,4,2],false),(0x2222222222222222,4,[3,4,2],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,6,[1,3,4,2],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0x5555555555555555,4,[2,1,3,4],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
 · exact s10_s_3
 · exact s10_s_4
 · exact s10_s_5
 · exact s10_s_6
 · exact s10_s_7
 · exact s10_s_8
 · exact s10_s_9
 · exact s10_s_10
 · exact s10_s_11
 · exact s10_s_12
 · exact s10_s_13
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(0,1,3)]),(11,[]),(12,[]),(10,[]),(10,[(0,2,3)]),(10,[(3,2,3)]),(13,[]),(10,[(0,1,3),(1,4,0)]),(10,[(0,1,3),(0,2,3)])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[3,6,7,11,12,13,14,15,17,19,22,23,25,27],[0,1,2,4,5,8,9,10,16,18,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[8,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000,0x8000000]
def s10_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x400,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 19 19 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65539,5) else (12,5)) else (65542,4)) else (65541,3)) else (bif bt v 2 then (65537,3) else (5,3))) else (bif bt v 1 then (65544,2) else (65536,2)))
def s10s:=Packed.states g_in5 g_bank 12
def s10h:=Packed.hints s10_code
def s10_d_4:=s10s 13 [0x1a7441238e869d1c5c,0x2d256c7c2091c9593a,0xb638b81511c5634f8e,0xdd1c741ed820471d07,0xc5c1c15304a9c81023,0x4ae8dc7051cb41111]
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 19 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide+kernel)
def s10_x_4:=toC16 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4:13=s10_d_4.length:=rfl
def s10_d_5:=s10s 46 [0x71792c238ac95f1c5e,0x6a11c5e1048e2b0824,0xe2f036471782d638bc,0x15810238bd98717a50,0x401c5e1c1532b02047,0x7162f021c5e1c0952f,0x106c95d2c63e0c78dc,0x908fe54027a5947c08,0x81cc570a88dcd3e3f0,0x1ed8f43563e81989e0,0x47b60812b820435656,0x70408f74aa3db04095,0x4a95e0054caf001025,0x5237a03e8140bc1530,0x688dc8a23d1258f81,0xf0888f4a162782284f,0x508fc28e3]
set_option maxHeartbeats 0 in
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nl:=13) (nx:=s10_x_4) (s10h 40 19 [0x1c000e000f280145aa,0xdd80200020126dc980,0x360034730064a0058c,0x7c00b1e4803813ac80,0x401e0803a]) s10_cfg s10_l_4 s10_n_4 rfl (by decide+kernel)
def s10_x_5:=toC16 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5:46=s10_d_5.length:=rfl
def s10_d_6:=s10s 15 [0x43f06c8fc13e3f1c3e,0x370408dc1023fcc3f9,0x8fdb0fe00fc60fc2a6,0x2c3f043f283f04a]
set_option maxHeartbeats 0 in
theorem s10_l_6:LevelN true s10_T 6 s10_d_6:=levelStep_fast (nl:=46) (nx:=s10_x_5) (s10h 70 19 [0x3200125780125aaaa,0x4801b27c0059401a28,0xc00e9400a280385002,0x28801e17b8014577ae,0x367b641de61e003800,0x250040a00486d18000,0x8ccb801e001c001,0x1b3cf4dc71e00389e0]) s10_cfg s10_l_5 s10_n_5 rfl (by decide+kernel)
def s10_x_6:=toC16 s10_d_6
set_option maxHeartbeats 0 in
theorem s10_n_6:15=s10_d_6.length:=rfl
def s10_d_7:=s10s 1 [31]
set_option maxHeartbeats 0 in
theorem s10_l_7:LevelN true s10_T 7 s10_d_7:=levelStep_fast (nl:=15) (nx:=s10_x_6) (s10h 9 19 [0xb5552b]) s10_cfg s10_l_6 s10_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T:Nat:=0xac00ac00ac00ac0
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s11_B s4_B s4_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[64,0x80,0x200,0x800]
def s11_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 12
def s11h:=Packed.hints s11_code
def s11_d_4:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_4:LevelN true s11_T 4 s11_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 1 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T:Nat:=0x9898989898989898
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s12_B s0_B s0_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[8,16,0x80]
def s12_QM:List Nat:=[1,2,4,32,64]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 1 31 3 5 32 0x421 0x7fff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in3 g_bank 12
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [7]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x98b898b898b898b8
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s13_B s12_B s12_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[8,16,32,0x80,0x800,0x1000,0x8000]
def s13_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in4 g_bank 12
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T:Nat:=0x98b8d8f098b8d8f0
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s14_B s12_B s12_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xaaaa0000aaaa,3,[1,2,3],false):=mkSlice (w:=1) s14_B s9_B s9_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0xcc00cc00cc00cc,3,[0,2,4],false):=mkSlice (w:=2) s14_B s9_B s9_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true):=mkSlice (w:=4) s14_B s11_B s11_L (by decide+kernel)
theorem s14_s_4:SliceProp true s14_R s14_T (0xff00ff00ff00ff00,5,[1,0,2,4],false):=mkSlice (w:=8) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_5:SliceProp true s14_R s14_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s14_B s13_B s13_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xff000000ff000000,4,[0,1,2],false),(0xaaaa0000aaaa,3,[1,2,3],false),(0xcc00cc00cc00cc,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true),(0xff00ff00ff00ff00,5,[1,0,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
 · exact s14_s_3
 · exact s14_s_4
 · exact s14_s_5
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[4,5,6,7,11,12,14,15,19,20,21,23,27,28,31],[0,1,2,3,8,9,10,13,16,17,18,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[16,32,64,0x80,0x800,0x1000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x10000000,0x80000000]
def s14_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x2000,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 6 6 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s14s:=Packed.states g_in5 g_bank 12
def s14h:=Packed.hints s14_code
def s14_d_5:=s14s 3 [0x5c2f2037f03f]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 6 [0]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide+kernel)
def s14_x_5:=toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5:3=s14_d_5.length:=rfl
def s14_d_6:=s14s 1 [31]
set_option maxHeartbeats 0 in
theorem s14_l_6:LevelN true s14_T 6 s14_d_6:=levelStep_fast (nl:=3) (nx:=s14_x_5) (s14h 2 6 [1]) s14_cfg s14_l_5 s14_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T:Nat:=0x2ca02ca02ca02ca
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xff00ff00ff00ff,3,[1,0,2],false):=mkSlice (w:=0) s15_B s9_B s9_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,8,64,0x80,0x200]
def s15_QM:List Nat:=[1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65544,1))
def s15s:=Packed.states g_in4 g_bank 12
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 2 [0x568b8e1e]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 2 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
def s15_x_3:=toC16 s15_d_3
set_option maxHeartbeats 0 in
theorem s15_n_3:2=s15_d_3.length:=rfl
def s15_d_4:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=2) (nx:=s15_x_3) (s15h 1 2 [0]) s15_cfg s15_l_3 s15_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T:Nat:=0xaca0aca0aca0aca
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s16_B s2_B s2_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,64,0x80,0x200,0x800]
def s16_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in4 g_bank 12
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x88b888b888b888b8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s17_B s2_B s2_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s17_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 12
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0xaaecaaecaaecaaec
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
def s18_Z:List SliceD:=[]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=fun _ h=>by cases h
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s18_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 12
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 0 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0xacecacecacecacec
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
def s19_Z:List SliceD:=[]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=fun _ h=>by cases h
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide+kernel)
def s19_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s19_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 12
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 0 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x88aad8f888aad8f8
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x3333333333333333,5,[2,0,4,3],false):=mkSlice (w:=0) s20_B s15_B s15_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xff000000ff00,3,[1,2,0],false):=mkSlice (w:=8) s20_B s9_B s9_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0x33003300330033,3,[0,2,4],false):=mkSlice (w:=0) s20_B s9_B s9_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xf000f000f000f000,3,[4,0,1],true):=mkSlice (w:=12) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_4:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true):=mkSlice (w:=4) s20_B s16_B s16_L (by decide+kernel)
theorem s20_s_5:SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[0,2,1,4],false):=mkSlice (w:=0) s20_B s18_B s18_L (by decide+kernel)
theorem s20_s_6:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[1,0,2,4],false):=mkSlice (w:=8) s20_B s17_B s17_L (by decide+kernel)
theorem s20_s_7:SliceProp true s20_R s20_T (0xffff0000ffff,4,[1,2,0,3],false):=mkSlice (w:=0) s20_B s19_B s19_L (by decide+kernel)
theorem s20_s_8:SliceProp true s20_R s20_T (0x3030303030303030,3,[3,4,0],true):=mkSlice (w:=4) s20_B s9_B s9_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x3333333333333333,5,[2,0,4,3],false),(0xff000000ff00,3,[1,2,0],false),(0x33003300330033,3,[0,2,4],false),(0xf000f000f000f000,3,[4,0,1],true),(0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true),(0xff00ff00ff00ff,4,[0,2,1,4],false),(0xff00ff00ff00ff00,4,[1,0,2,4],false),(0xffff0000ffff,4,[1,2,0,3],false),(0x3030303030303030,3,[3,4,0],true)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
 · exact s20_s_4
 · exact s20_s_5
 · exact s20_s_6
 · exact s20_s_7
 · exact s20_s_8
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(2,0,2)]),(0,[(2,1,3)]),(8,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,6,7,11,12,14,15,17,19,21,23,27,31],[0,1,2,8,9,10,13,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,16,32,64,0x80,0x800,0x1000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s20_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 11 11 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65537,3) else (9,3)) else (65541,2)) else (65544,1))
def s20s:=Packed.states g_in5 g_bank 12
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [0x8a633]
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 11 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide+kernel)
def s20_x_3:=toC16 s20_d_3
set_option maxHeartbeats 0 in
theorem s20_n_3:1=s20_d_3.length:=rfl
def s20_d_4:=s20s 13 [0xd155d25a4aae92ce55,0x952cb674597558aa41,0x20534b58f48aa2f740,0x192d2da3d2009529b6,0x4a8a25b635]
set_option maxHeartbeats 0 in
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nl:=1) (nx:=s20_x_3) (s20h 2 11 [59]) s20_cfg s20_l_3 s20_n_3 rfl (by decide+kernel)
def s20_x_4:=toC16 s20_d_4
set_option maxHeartbeats 0 in
theorem s20_n_4:13=s20_d_4.length:=rfl
def s20_d_5:=s20s 10 [0xc80dd2de3fec3f743d,0xf6c3b143f3518feb0d,0x4a8ec12a3]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=13) (nx:=s20_x_4) (s20h 18 11 [0x4d77d151875e65950]) s20_cfg s20_l_4 s20_n_4 rfl (by decide+kernel)
def s20_x_5:=toC16 s20_d_5
set_option maxHeartbeats 0 in
theorem s20_n_5:10=s20_d_5.length:=rfl
def s20_d_6:=s20s 1 [31]
set_option maxHeartbeats 0 in
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nl:=10) (nx:=s20_x_5) (s20h 5 11 [0]) s20_cfg s20_l_5 s20_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T:Nat:=0xae2aa000ae2aa
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,10,14),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s21_B s15_B s15_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xff000000ff00,3,[2,0,1],false):=mkSlice (w:=8) s21_B s9_B s9_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[4,3,1,2],true):=mkSlice (w:=1) s21_B s7_B s7_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xcccccccccccccccc,5,[0,2,3,4],false),(0xff000000ff00,3,[2,0,1],false),(0xaaaaaaaaaaaaaaaa,4,[4,3,1,2],true)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(2,1,3)])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,7,9,13,14,15,17,19],[0,2,4,6,8,10,11,12,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,32,0x80,0x200,0x2000,0x4000,0x8000,0x20000,0x80000]
def s21_QM:List Nat:=[1,4,16,64,0x100,0x400,0x800,0x1000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 4 4 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s21s:=Packed.states g_in5 g_bank 12
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 7 [0x69220550c28dc7be3d,0x49262e04d49170e0a2,0x48615]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
def s21_x_4:=toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4:7=s21_d_4.length:=rfl
def s21_d_5:=s21s 10 [0x3d143f203f1c3fec3f,0xfc60fc1023f383d24,0x4a8fdb]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=7) (nx:=s21_x_4) (s21h 7 4 [0x67a78]) s21_cfg s21_l_4 s21_n_4 rfl (by decide+kernel)
def s21_x_5:=toC16 s21_d_5
set_option maxHeartbeats 0 in
theorem s21_n_5:10=s21_d_5.length:=rfl
def s21_d_6:=s21s 1 [31]
set_option maxHeartbeats 0 in
theorem s21_l_6:LevelN true s21_T 6 s21_d_6:=levelStep_fast (nl:=10) (nx:=s21_x_5) (s21h 5 4 [0]) s21_cfg s21_l_5 s21_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T:Nat:=0x88ba88ba88ba88ba
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
def s22_Z:List SliceD:=[]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=fun _ h=>by cases h
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s22_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 12
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 0 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:Nat:=0x8888bab88888bab8
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xf000f000f000f000,3,[4,1,0],true):=mkSlice (w:=12) s23_B s2_B s2_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xffff0000ffff,4,[0,2,3,1],false):=mkSlice (w:=0) s23_B s18_B s18_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s23_B s17_B s17_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s23_B s22_B s22_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xf000f000f000f000,3,[4,1,0],true),(0xffff0000ffff,4,[0,2,3,1],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,7,9,11,12,13,15,19,23,27,31],[0,1,2,6,8,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,16,32,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s23_QM:List Nat:=[1,2,4,64,0x100,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 4 4 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65544,1))
def s23s:=Packed.states g_in5 g_bank 12
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 2 [0x250bc1b23b]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 4 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
def s23_x_4:=toC16 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4:2=s23_d_4.length:=rfl
def s23_d_5:=s23s 1 [31]
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=2) (nx:=s23_x_4) (s23h 1 4 [0]) s23_cfg s23_l_4 s23_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T:Nat:=0x88b8f0f088b8f0f0
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,18,19),(1,17,19),(2,0,4),(3,20,28),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s24_B s17_B s17_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s24_B s9_B s9_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true):=mkSlice (w:=4) s24_B s8_B s8_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xffff0000ffff0000,4,[0,1,2,3],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[4,5,6,7,12,13,14,15,19,20,21,23,27,31],[0,1,2,3,8,9,10,11,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[16,32,64,0x80,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s24_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 3 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in5 g_bank 12
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [31]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 3 [0]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0x8898889888988898
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s25_B s12_B s12_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[8,16,0x80,0x800,0x8000]
def s25_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 12
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T:Nat:=0x88f088f088f088f0
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s26_B s9_B s9_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s26_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 12
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 1 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T:Nat:=0xac00ac00ac00ac
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[4,8,32,0x80]
def s27_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 12
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 0 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def stop_T:Nat:=0xff00222a0e0a222a
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,17,49)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0x808080800000000,3,[3,4],true):=mkSlice (w:=35) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0xff00ff00,5,[0,4,1,2],false):=mkSlice (w:=8) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[3,4,0,1],false):=mkSlice (w:=32) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x2222000022220000,3,[2,5,3],true):=mkSlice (w:=17) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xf000f00,3,[4,0,1],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[3,5,0,1,2],false):=mkSlice (w:=16) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x303000003030000,3,[3,0,5],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xc0c0c0c00000000,4,[3,4,0],false):=mkSlice (w:=34) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0x808080808080808,4,[5,3,4],true):=mkSlice (w:=3) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x3333000033330000,4,[3,5,0,2],false):=mkSlice (w:=16) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,4,3],true):=mkSlice (w:=33) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0x3000300030003000,3,[5,0,4],false):=mkSlice (w:=12) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x8888888888888888,6,[2,5,3,4],true):=mkSlice (w:=3) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xcccccccc00000000,5,[3,4,0,2],false):=mkSlice (w:=34) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[3,0,1,5],false):=mkSlice (w:=16) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0x8888888800000000,4,[2,3,4],true):=mkSlice (w:=35) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xc0c0c0c,3,[4,0,3],false):=mkSlice (w:=2) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x3030303000000000,3,[3,0,4],false):=mkSlice (w:=36) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[1,2,4,3],true):=mkSlice (w:=33) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0x3030303030303030,4,[3,5,0,4],false):=mkSlice (w:=4) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x3333333333333333,6,[3,5,0,2,4],false):=mkSlice (w:=0) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[3,5,0,2],false):=mkSlice (w:=18) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xf000f000f000f000,4,[5,4,0,1],false):=mkSlice (w:=12) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xaa00aa00,3,[2,1,4],true):=mkSlice (w:=9) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[3,4,0,1],false):=mkSlice (w:=36) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[4,3,0,5],false):=mkSlice (w:=2) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xa000a000a000a000,3,[1,4,5],true):=mkSlice (w:=13) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0x8888000088880000,3,[2,5,3],true):=mkSlice (w:=19) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[4,5,0,2,1],false):=mkSlice (w:=8) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xcccccccc,4,[4,0,3,2],false):=mkSlice (w:=2) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xffffffff,7,[0,3,4,1,2],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[3,4,0,1,5],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[1,4,3],true):=mkSlice (w:=37) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0x3300330033003300,4,[5,0,4,2],false):=mkSlice (w:=8) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[1,4,3,5],true):=mkSlice (w:=5) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xaaaaaaaa,4,[2,1,3,4],true):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,4,5,3],true):=mkSlice (w:=1) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0x303030300000000,3,[3,0,4],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x808080800000000,3,[3,4],true),(0xff00ff00,5,[0,4,1,2],false),(0xf0f0f0f00000000,5,[3,4,0,1],false),(0x2222000022220000,3,[2,5,3],true),(0xf000f00,3,[4,0,1],false),(0xffff0000ffff0000,6,[3,5,0,1,2],false),(0x303000003030000,3,[3,0,5],false),(0xc0c0c0c00000000,4,[3,4,0],false),(0x808080808080808,4,[5,3,4],true),(0x3333000033330000,4,[3,5,0,2],false),(0xa0a0a0a00000000,4,[1,4,3],true),(0x3000300030003000,3,[5,0,4],false),(0x8888888888888888,6,[2,5,3,4],true),(0xcccccccc00000000,5,[3,4,0,2],false),(0xf0f00000f0f0000,4,[3,0,1,5],false),(0x8888888800000000,4,[2,3,4],true),(0xc0c0c0c,3,[4,0,3],false),(0x3030303000000000,3,[3,0,4],false),(0xaaaaaaaa00000000,5,[1,2,4,3],true),(0x3030303030303030,4,[3,5,0,4],false),(0x3333333333333333,6,[3,5,0,2,4],false),(0xcccc0000cccc0000,4,[3,5,0,2],false),(0xf000f000f000f000,4,[5,4,0,1],false),(0xaa00aa00,3,[2,1,4],true),(0xf0f0f0f000000000,4,[3,4,0,1],false),(0xc0c0c0c0c0c0c0c,5,[4,3,0,5],false),(0xa000a000a000a000,3,[1,4,5],true),(0x8888000088880000,3,[2,5,3],true),(0xff00ff00ff00ff00,7,[4,5,0,2,1],false),(0xcccccccc,4,[4,0,3,2],false),(0xffffffff,7,[0,3,4,1,2],false),(0xf0f0f0f0f0f0f0f,7,[3,4,0,1,5],false),(0xa0a0a0a000000000,3,[1,4,3],true),(0x3300330033003300,4,[5,0,4,2],false),(0xa0a0a0a0a0a0a0a0,4,[1,4,3,5],true),(0xaaaaaaaa,4,[2,1,3,4],true),(0xaaaaaaaaaaaaaaaa,8,[1,2,4,5,3],true),(0x303030300000000,3,[3,0,4],false)]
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(12,[(0,1,3)]),(25,[]),(26,[]),(27,[]),(28,[]),(12,[(0,2,3)]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(28,[(2,0,1)]),(34,[]),(31,[(0,0,1)]),(31,[(0,1,4)]),(35,[]),(1,[(2,1,3)]),(12,[(3,2,3)]),(28,[(0,0,2)]),(36,[(0,2,4)]),(5,[(1,1,4)]),(1,[(2,0,2)]),(36,[(0,2,3)]),(37,[]),(30,[(2,0,2)]),(5,[(3,1,2)]),(28,[(3,0,2)]),(28,[(2,2,4)]),(28,[(2,0,3)]),(30,[(0,0,2)]),(30,[(2,2,4)]),(36,[(2,2,3)]),(30,[(1,2,4)]),(36,[(3,2,4)]),(36,[(3,1,2)]),(30,[(3,2,3)]),(30,[(0,2,3)]),(36,[(3,1,4)]),(30,[(2,0,4)]),(30,[(0,1,3)]),(28,[(0,0,3)]),(31,[(0,0,3)]),(28,[(2,0,4)]),(30,[(2,1,4)]),(28,[(1,0,4)]),(36,[]),(36,[(0,2,3),(0,2,4)]),(36,[(1,1,2)]),(30,[(0,0,2),(3,5,3)]),(36,[(2,2,4)]),(12,[(0,2,3),(0,1,3)]),(36,[(0,2,4),(2,2,3)]),(36,[(0,3,4)]),(36,[(0,2,3),(3,1,2)]),(36,[(0,2,3),(1,5,1)]),(30,[(0,0,3)]),(36,[(0,2,4),(3,1,4)]),(30,[(0,0,2),(3,5,1)]),(36,[(1,1,4)]),(36,[(3,1,4),(3,5,2)]),(36,[(0,2,3),(3,1,4)]),(12,[(0,1,3),(1,4,0)]),(36,[(3,2,4),(1,5,1)]),(28,[(2,0,1),(2,5,3)]),(28,[(0,0,2),(1,5,4)]),(36,[(2,0,2)]),(36,[(1,2,4)]),(36,[(0,2,3),(2,0,2)]),(36,[(3,2,3)]),(36,[(0,2,4),(3,5,0)]),(28,[(3,0,2),(1,5,1)]),(28,[(2,0,1),(2,0,3)]),(36,[(0,2,4),(2,0,2)]),(30,[(0,1,3),(3,5,0)]),(30,[(2,0,4),(2,1,4)]),(36,[(2,2,3),(2,2,4)]),(30,[(3,2,3),(0,1,3)]),(36,[(0,2,4),(1,1,4)]),(36,[(0,2,3),(3,5,0)]),(36,[(0,3,4),(3,5,2)]),(36,[(1,1,4),(0,5,2)]),(36,[(2,3,4)]),(36,[(2,3,4),(3,5,2)]),(36,[(3,2,4),(3,5,3)]),(36,[(1,1,4),(0,5,0)]),(28,[(2,0,1),(2,2,4)]),(36,[(0,2,3),(3,5,1)]),(28,[(2,0,1),(0,5,3)]),(30,[(0,0,3),(0,1,3)]),(36,[(2,2,3),(2,0,2)]),(30,[(0,1,3),(1,5,0)]),(36,[(0,3,4),(1,5,1)]),(36,[(3,1,2),(3,5,0)]),(36,[(3,1,4),(0,2,3),(1,5,6)]),(36,[(2,2,4),(2,0,2)]),(28,[(1,0,4),(2,5,1)]),(28,[(2,0,1),(0,0,3)]),(36,[(0,3,4),(3,2,4)]),(28,[(2,2,4),(2,0,4)]),(36,[(3,1,2),(2,0,2)]),(36,[(2,0,2),(3,5,3)]),(36,[(1,2,4),(0,5,3)]),(36,[(2,0,2),(3,5,4)]),(36,[(1,1,2),(0,5,3)]),(36,[(0,3,4),(2,0,2)]),(36,[(2,2,4),(3,5,0)]),(36,[(3,1,4),(2,0,2)]),(28,[(1,2,4)]),(36,[(2,0,2),(1,5,4)]),(36,[(1,1,4),(2,0,2)]),(36,[(2,0,2),(1,5,1)]),(36,[(2,3,4),(2,0,2)]),(36,[(2,0,2),(0,2,3),(1,1,6)]),(36,[(2,0,2),(3,5,3),(1,1,6)]),(36,[(2,0,2),(1,5,3)]),(36,[(2,3,4),(3,2,4)]),(36,[(2,0,2),(3,5,3),(2,1,6)]),(28,[(1,2,4),(1,0,4)]),(28,[(2,2,4),(0,0,3)]),(36,[(2,0,2),(0,4,3),(1,1,6)]),(36,[(2,0,2),(0,2,3),(2,1,6)]),(36,[(2,0,2),(1,1,4),(3,5,6)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,9,13,17,19,25,26,27,33,35,37,41,45,56,57,58,59,60,61,62,63],[0,2,4,6,7,8,10,11,12,14,15,16,18,20,21,22,23,24,28,29,30,31,32,34,36,38,39,40,42,43,44,46,47,48,49,50,51,52,53,54,55])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,32,0x200,0x2000,0x20000,0x80000,0x2000000,0x4000000,0x8000000,0x200000000,0x800000000,0x2000000000,0x20000000000,0x200000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 147 147 0x1ffffffffff 23 41 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (65539,11)) else (81,10)) else (bif bt v 9 then (75,10) else (73,10))) else (bif bt v 8 then (bif bt v 9 then (64,10) else (61,10)) else (bif bt v 9 then (60,10) else (48,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (47,10) else (44,10)) else (bif bt v 9 then (10,10) else (7,10))) else (bif bt v 8 then (63,9) else (57,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (55,9) else (54,9)) else (bif bt v 8 then (53,9) else (52,9))) else (bif bt v 7 then (bif bt v 8 then (51,9) else (49,9)) else (bif bt v 8 then (42,9) else (13,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (50,8) else (46,8)) else (bif bt v 7 then (45,8) else (43,8))) else (bif bt v 6 then (bif bt v 7 then (41,8) else (39,8)) else (bif bt v 7 then (37,8) else (34,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (33,8) else (29,8)) else (bif bt v 7 then (28,8) else (2,8))) else (bif bt v 6 then (40,7) else (38,7))) else (bif bt v 5 then (bif bt v 6 then (36,7) else (35,7)) else (bif bt v 6 then (32,7) else (31,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (27,7) else (25,7)) else (bif bt v 6 then (23,7) else (16,7))) else (bif bt v 5 then (bif bt v 6 then (12,7) else (3,7)) else (30,6))) else (bif bt v 4 then (bif bt v 5 then (24,6) else (22,6)) else (bif bt v 5 then (21,6) else (20,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (19,6) else (17,6)) else (bif bt v 5 then (14,6) else (11,6))) else (bif bt v 4 then (bif bt v 5 then (9,6) else (1,6)) else (6,5))) else (bif bt v 3 then (bif bt v 4 then (5,5) else (4,5)) else (65544,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65543,4) else (65542,4)) else (bif bt v 3 then (65541,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 12
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 4 [0x2dac1a20009814ece0,0x5eb4400d3029d9a118,0x23300]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 147 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:4=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 147 147 4 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=4) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 56 [0x12fc8e2000812f4102,0x934a1c26a735297008,0x849a62801269432410,0xf4240413e842104000,0x3e32402a7c21083009,0x7cd100f87c26486440,0x81a20b31af95280d0d,0x110404b13444100765,0x8809115cd1000bbc45,0xf42020ef000bb0e2a0,0x9864c8b24b0015082e,0x20949c106a116c3264,0x22026e6a07b425220d,0x41a81291009934825,0x6e6a180c99c3443267,0xc19310099348326202,0x67864c41a49710c992,0x8d5253180c994f4d21,0x95884101061c218c0,0x59380ff0412b314112,0x92c1c711093822109,0x820d8002d1a0652c11,0x8c96811705e9689733,0x6d44230205e9c40bd0,0xc082dac12040223341,0xdac1104016d60d1108,0xbd481814ecb88c682,0x1a0f782f51040083de,0xeb4442302600bd4810,0x4631a600bd44103005,0x22eb06862a0606ab3]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 11 147 [0x961d20a2a1a274529,0]) (by decide+kernel)
def stopd4_1:=stops 20 [0x35ac1a1a26981ab4d4,0x9804406302600bf404,0x3306860c660d0d18c0,0xe32c6068a029fb0346,0x8c24f0461c62a08230,0x508c288117c40264d8,0x5c8c604ab91c400176,0x5c8c6046afe4712c0,0x210826e042022046b1,0x80541c91084020e4c,0x15082ec6368]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 5 148 [0xffd204b049]) (by decide+kernel)
def stop_d_4:=(stopd4_0++stopd4_1)
theorem stop_l_4:stopL4 stop_d_4:=(LA stopl4_0 stopl4_1)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:76=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 147 147 76 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=76) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 56 [0xe5006b323ca86209e,0xa0d704eab24819524d,0x83fdd5236400b4dd19,0x66c981f1973387c65c,0x1b4007c748d930007c,0x60812e15538c7ca504,0x3a825c9b0cf8204b9a,0x4786bc5f12889d48f1,0xa8be19f484f09d42aa,0xaa5e49d13aa5dc9e4b,0x35e08974bd89d49b13,0x25c35e88970446325c,0x1af27435e209e231a2,0xb301af26c35f109d90,0x20dc0bc882f035f489,0x8278c000bc9b2002f2,0x97d274c094c9b1298,0xda0016b5465a5fc5f0,0xb7e0146705bc2be28,0xf85bcc0a368d6a289e,0x260c5f129e023d3022,0x4940895a11e3e7104f,0x21f48e1491021b08e1,0x6e28dad80860e14a10,0xeae80860e14a1057cd,0x825e385244088ca38,0xc8385214]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 1 147 [45]) (by decide+kernel)
def stopd5_1:=stops 56 [0xc2822840010c1c2942,0x2928c03070a48810c1,0x40e31c2922040b91c,0x502650a0f88028290a,0x1d5200141c29480050,0x22a80870a4881be385,0x20b1c2928a80df1c29,0x7c451b408a8a38ea04,0x84214001a609932cc0,0xce479ae47174001a63,0x49f00860e0c4a44008,0xda0d187c49b0d08e0c,0xe24068c71b21f11820,0x2e41326c82e47243,0x4a08368002e4708460,0xabf23e230e686587c,0x406d8e3caa0e48790e,0xa9238f2a838a8e795,0x43e130a3d952d213d5,0x9e35d8e487c082c72,0x1298e63054d26ca9a2,0xbd03c81025ec1c6081,0xf40da04bd044790204,0x9c6001025e02060012,0x5cb304bf22ea30204b,0xc4bc04b889cb306f82,0x2f8204b86ccf235e86,0x195a1db098a43b130e,0x219a2a306395a13115,0x44831c]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 4 147 [0x513ff2]) (by decide+kernel)
def stopd5_2:=stops 56 [0x70546108f18e831cad,0xc098a4086e00098a43,0xc06384e4bc09889dcb,0x6c800638837018e20b,0x7b0ee86ccba300018e,0x309c93c1dda05d2624,0x2744f2209e4c58be36,0x8c8f1068a8cab0098d,0xe463a47a63c5f1078a,0x10635f8be279684789,0xa96608872398002214,0x841ac0880808830212,0x86988a415234c4520,0xa9362554410d304255,0xba46988a42364b8012,0x23d9808d9034c45211,0xc10d94b3049932cd32,0xfaf84ee5e021b28434,0x24086e007c90dc4ca8,0x747d6109d003eb275f,0x83b063e109d0031f2,0x3bef8e97c5841d809f,0xc1b12f03bef8b1d208,0x4d3529780849a18e57,0x8934a17224d3539722,0x849a5a]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 8 147 [0x809604289ffdb1]) (by decide+kernel)
def stopd5_3:=stops 56 [0x93c09f14484009349d,0x7813e41401e7c510,0x41403ec86680f4f8cd,0x9a0f104f8cd0009f0c,0x600068be334002a5f1,0xe90169f19a0013e488,0x99a0013e10861804f8,0x9300013e424002190,0x2120013e4140027d49,0x8054f8cd0009f42414,0x1d20153e32402a7c74,0x42180c900f8cd30f8b,0x909005864266807c58,0x9d00f8b52424c007c5,0x420dc23484274011a4,0x30fa11b3086424ebe8,0xe022540433463e90bc,0x41aaa0404371408f86,0x45e00061a83540095d,0x153cd50046b506aa8e,0x7a5066802a893a014,0x84e8023693a9971f4,0x99b3540266541aa46d,0x10841b846f844e8050,0x3c0f3e45d185108d95,0xd8979807da538d9c41,0x4710]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 17 151 [0x85d20a1a10a1a02581,0x3a4a0a1a74a86]) (by decide+kernel)
def stopd5_4:=stops 56 [0xca01af97280d0fbcd3,0xc909a1af96a35fb85,0xc74a034c0322280130,0x4901300d7121059b00,0x56781be18e304c0324,0xcb04185aa71861f09,0x40cc02cc31964730c5,0x4462a0634c00b5c314,0x608342108302541922,0x1b7020c7198041a120,0xc0830440d602072864,0xc210a041b50c9122d,0x7c265864400632c02a,0x370632c31b04ab0018,0x6c3364c046c31a60,0x5ae19033000d8a6998,0x67b039625934c16600,0x4d6d81cb9869872e61,0xb0afcc0f09a7304078,0x3181e33133e59a6747,0x1ac9a117cf154cb341,0xe9859989908d399084,0x3db010833b74c0869e,0x64d857c2924d852441,0x1cc1490429c20dd039,0x83072c10a38c105845,0x584520c149042810a,0x1b0396085207b01]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 13 158 [0x494b4d450a7468685d,0xa547]) (by decide+kernel)
def stopd5_5:=stops 56 [0x39608b3d8086d22906,0x34cc05249b001cb26c,0x6d81cb4469ec0e582,0x20507850604283c2e1,0xa3382be08507850304,0x2280980a70920375a0,0xc0a10a70831a6029c,0x63638270672c0429c2,0xa004c052422d90498e,0x98765816a80d301488,0x6781be28e340783b26,0x1e0454538c10b5451c,0xd821067021b58c1491,0xa10a40c14210290616,0x2810a836e0428e3300,0x883021b48a08832c04,0xdb810a0881820b08a0,0x3c0370a32c8ea28219,0xd193660aaa4d955441,0x9b8005026416a85004,0x7e2085368456477042,0x111593cb07e24d88ac,0x477086e6e11593616,0x822ab966207e210da1,0x659896d5166c02c65a,0x551a60c906292ea82c,0x686380062aa34f8031,0x219c0dd18d0c706e92,0xdd12eb43381ba90]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 5 160 [0x2829249]) (by decide+kernel)
def stopd5_6:=stops 56 [0x166c1a383544f698b6,0x5827b25d34a2f89ed5,0x40089624c150db4b3,0xe84b1343d101a25891,0xa0008fc45118c04b11,0x8c00282dd368a0b74b,0x8d44189a1b52006228,0x2801de089242001778,0x9222b96a801de68922,0x150115c9b077e02472,0x98804ca140ef000bb3,0x6496a8096868888006,0x8a8a0005de82888923,0x6782ef422200177a03,0x38848007c9c1086001,0xba1800d964798000f9,0x7cc210670007c8809,0xc420c59970831620ce,0x9a6e0022c93c4591f8,0x393c6000734da90003,0x413c9a91b793636f4d,0x81169372045a4e88b4,0x16c45a4d88b48b24f1,0x62a5104f08b43264b9,0xdc00129386a9815293,0x380973668fc1e33820,0xc252209e152e023c25,0x3da5592c]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 37 161 [0x5bd23449485125d4db,0x2751a4829214494852,0x3a414344214df19525,5]) (by decide+kernel)
def stopd5_7:=stops 56 [0xf684a4d30f6956cb3,0x129104b04a4d9a5b00,0xe26ac2524b98094926,0x3100993683c62026e6,0x281c42000dc5e1921e,0x79c106e3c39c8f800f,0x64ce1aa6045e70d911,0x2820da0009e5042800,0xc2dc8ea04f391d422f,0x6e26b47d79c8d9e7c3,0x2f1009936845e2026e,0x36193104b064c413c2,0x9e93c6032649980c99,0x9334c0064ca7a6b002,0xe085e009a9cc0059e1,0x20811a992407f95749,0x794c7a60046a639822,0x4531e849311ecf4344,0xda67300233a633811b,0xcc087e62df39810c8c,0xcb64d8a62d935e0931,0x931cc0ac26399326c,0x39a7024c791aa47e8c,0x72d83e60931e409334,0x260883180498f20418,0x1264500020c39ac001,0x872d8c000499129000,0xc3842785c21]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 35 169 [0x36143599b74a8e8732,0xa4d51050d0850d0bff,0x2ba1a0aca3774b4914,0xfff20a]) (by decide+kernel)
def stopd5_8:=stops 56 [0xb7b07180170861cd6,0x2dda1a718102dce304,0xc419c0fb002d333900,0xa665c8002d333400b4,0x10137000b8c9e30005,0x4d0c730002026d4800,0xb423cd121719ac1f52,0xe82e3278d0b8c9e0fa,0x124d0f100082424901,0x43734170048491e212,0x8e594089084900022,0xa21894089243281fe,0x40ff00090594001121,0x95a0a625000449419,0x4426e4a11097800112,0x9593a4825620dc9400,0x92106e0884e1780ff0,0x8e48d90e383fc9d0e3,0x97239800884e1b8603,0x41936a3f1b54114e08,0xaa0ff0410c70448404,0x89236bb43c401223e9,0x358442109ec06d9247,0xdc2af83fe91b4b0908,0xff4830e6d03fe2061c,0x6137200cb009b72781,0x30447f2ccc004dd9b4,0x40ba4de8fa088fe10d,0x5a3]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 32 181 [0x6929249489ffd25369,0xa4ad0510d24a828828,0x6200620289294a4a5,8]) (by decide+kernel)
def stopd5_9:=stops 56 [0x3ae819c005a300cb,0x358db620bc9c3252e4,0x9e006db106e004df88,0xe1b89969c11f40065c,0xa728658a9c11438c01,0x9c118e03d03d4cb002,0x36e91e03d7e31c00a,0x41eb0841b5086ea4d8,0x42023e67000456133,0x20958833a502842106,0xddc413c6250284818,0x1ac63f4234ff42106b,0x5e18fc37734ff0ddc4,0x837001b7c41b86df10,0xf021e020627d0958,0x21e1083580021e819c,0xc64e08b33008784698,0x234c36e209e0032726,0xe35065ce1e80931938,0x38e27d106e1204e083,0x90e389fc9d2b188278,0xc60ac64d980e38a04d,0x41ac0138a4d804e193,0x3001204e084600271c,0xb0e29c4500120ce084,0x44002ec2327105000b,0xdec01c424c001bc9c4,0x837526c55212b274c0,5]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 9 186 [0x2ff6f24ad242a32]) (by decide+kernel)
def stopd5_10:=stops 56 [0xb34240c166842106,0x4406632c02acc210a3,0xbd2d019e0817a7a06,0x22ec0b509182f4bcd4,0x1f980464b5603292d4,0xa735406a09d9aa9c9,0xf3708fc197084f00d4,0x37096c6e31bc00a848,0x397a897002a1d463ea,0x72b29e9a814e1973d1,0xc21ac035065cd6d419,0x2e10ced46e329f5065,0x7180050020681848c3,0xb306f840cb38c08206,0x7480102f4f2081889c,0x8c1079417a7a4605e9,0xb4f840c1a1a7181303,0x446682da7a2011185,0x40082dac130609cd2e,0x2dac0f840682dac110,0xd0f4242820b69e918,0x9f080d3005ea2216d6,0x20f782f4e4401ef05e,0x5edc360d07bc17a7a0,0x4bc1418205e9e82830,0x4009802f53022e82f,0x9802f4f84069802f51,0x11182395802f5a1e91,0x80446098242283]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 52 188 [0xaf48286869bc829d2,0x46d8d3a56c288d8527,0xa50a28d0db2a1a3a2f,0xa234eb79378d4d1668,0x24ade34e85157]) (by decide+kernel)
def stopd5_11:=stops 56 [0x81aacb54022334c111,0x1ef445002601ef485,0x96a485041ef39501a6,0xc0d5141b0686ab04e7,0x26078b035697845d34,0x182021ad34c0d10d68,0xb53c6030687880050,0x8d0f134c016a688260,0x600bf445030686ab02,0x4c0f14009804445002,0x818343463026070c60,0x318d303450302b39a2,0x864c66010d940b181a,0xa25a82cd8043263300,0x39e20980405aa22093,0xa68b0682ab3c583424,0x1661ad3cd0d358c016,0x8234e3021fa9c7b81,0x659c63c0817e81a02a,0x440d0093c11a6093a,0xe6861c63cd0d38c781,0x1e5869a03c53f34e31,0x4e3093c8b8c24f26e3,0xf037c16a699e06f843,0x411030599e06f8440c,0x88216aa754f10599e0,0x42d534c10b553ae7,0x2b0a8e3042d508698]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 95 191 [0x62806200648903242,0x520658065006580650,0xf9e94819824a066097,0x6689cf016001607539,0xa240c6080ce1206700,0xc031c20160480e0019,0x19013a068890340033,0x801c0740d000cf1d48,0x15d752903380348034,0x2c094819867e7819c,0xb067ba069003819e,0x334034c034c48198,0x369033c03380350035,0xd4120690903440340,0x7fe54a4]) (by decide+kernel)
def stopd5_12:=stops 56 [0x49e0816a69ee0410d3,0x1e89126680f4471334,0xcb4ec8fa03d1b94ce0,0x3c1580e69cc03d122c,0xa1334c08c49b1b7d82,0xb62f88c6713636fb01,0xc463431c46248d23d3,0xdce0861a6231684788,0xc34608d60430404418,0x4608d3901a3046a83e,0x6083580123c61a6603,0x2449e901a305d9aab0,0x2aa065c80049137001,0x37493c097249d03680,0xfa04f00054039e8350,0x4ba010da00aa81946b,0x13d5464982b49341,0xb9100993e0c15ac99,0xa30608be4c917c4138,0x6b44be4d8005c8804c,0x4f08f69df1ed3ba3d8,0x215184be4db68cd0cb,0xd36c157e47c368dc82,0x4c1530841adb810274,0x1ac1b9104f18054c23,0xb49b2b6882780278c4,0xade1e72e8c15]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 8 212 [0x28a34ab4c162]) (by decide+kernel)
def stopd5_13:=stops 56 [0x601be4d8005d84ecd5,0x3628835801b0c41b8,0x8461460002ecdd66a8,0x3000bb18d944464002,0x517c116e4734604a8e,0xb902fcce8cb0118e9e,0x9817208671254213c0,0xa19582e46702e45713,0x6e4672ae45d2a2dc8e,0x96e47316e410ce0459,0xf5a19632b2dc8ce2b9,0xf69c89e4f3b427a30d,0x3779366ede44f1bb45,0x37167227a36e5865ee,0x2278c72086d055f904,0x4f88dc8132110a115f,0x656157e46e055f9026,0xc6afe45d0cacc72368,0xa1a6253e44f1ac7913,0xe9a84b98a808d3016a,0xa80df34cc540fb9a69,0x4293c9ed17d3d63d98,0x12f03929021b86f10,0x5a109d0032d27465a1,0x1bf936001760a73546,0x5a08d9a637f084d80,0]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 17 214 [0x4e92742ffc828a30a2,0x679850d152]) (by decide+kernel)
def stopd5_14:=stops 56 [0x2045ee04698254d0e3,0x649709c97809504e4f,0x6b00dc08d3dc09a1c,0xcc220c6160234d6021,0x44181072441d808408,0x37006e041103580840,0x41c910860024b88,0x838a6b02842010a83,0xb23e9ab200065cdc00,0x8d390001071514000b,0x30048f08d9a6602360,0xee04d0220600127bcd,0x8324de64d83241864b,0x96aa2cc3220c98c65,0x25aa841e5c025aa8d3,0x96aa108900096aa34c,0x324d80542010a85000,0x20220c499084d822c9,0xb3683925841d812d2c,0x83ec65e6d06441920f,0x5a20d606484b497064,0x3683220c9106d03242,0x6c803799360c91032f,0xc99032f3643220c990,0x2c210c0c8832621b20,0x8cbc0618ab497001c9,0x81ac0588394d50588b,0x662e5084f6e130a208,0xc7b9c2e5086d4e4f89,0x9c49b0869a7c]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 6 219 [0xa20a20a2]) (by decide+kernel)
def stopd5_15:=stops 56 [0x649d2793ee3da7d47d,0x3da7e47d24e8427865,0x25a20d624f882f13f6,0x6e5820dadc2021b4b0,0x4fe88449b581f9106d,0xb0fde108358aeab09b,0xb853fe20d6170c2106,0x818420d600a01106e0,0x8e1083580127c41b83,0x4228004ae1c9108a05,0xe4c2106e000618724,0xd884500095c3762114,0xac1bb8420dc000c30d,0xdc18620d62bb895c41,0x40620d6061c2106b15,0x53580045c38a6b030d,0x2a105d98e002321c,0xb41764b8005d9244d6,0x461350002ec32e6b08,0x17631b0e2a2800176,0x99a0059e0bb18da220,0x22e1c5452400150,0xbb41640008c8715149,0x5d92451490005420,0xcba292045a0bb35640,0xc046c13269c8000bb0,0xb06f9a6602363f934c,0x4c9a66070308d33011,0xd000ab8264d9142c20,0x81bcc234c00e0c16a6,0xbca814d33037b84659,0x181]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 15 219 [0xc337b525bdbb5fe492,0x5b03786fbfc0de1]) (by decide+kernel)
def stopd5_16:=stops 14 [0xc0abe11a6607f708d3,0x6bc2364b982b4f2368,0xc21126c35e11ba4698,0x6e172975b82ca10d3d,0xcb84358186139086b,0x139086d6e37a936287,0x4e421b5b85ca10dadc,0xfc8]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 4 147 [0x4a6ddb]) (by decide+kernel)
def stop_d_5:=((((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))++((stopd5_4++stopd5_5)++(stopd5_6++stopd5_7)))++(((stopd5_8++stopd5_9)++(stopd5_10++stopd5_11))++((stopd5_12++stopd5_13)++(stopd5_14++(stopd5_15++stopd5_16)))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3)) (LA (LA stopl5_4 stopl5_5) (LA stopl5_6 stopl5_7))) (LA (LA (LA stopl5_8 stopl5_9) (LA stopl5_10 stopl5_11)) (LA (LA stopl5_12 stopl5_13) (LA stopl5_14 (LA stopl5_15 stopl5_16)))))
def stop_x_5:=toC16 stop_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_5:910=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 147 147 910 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=910) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 56 [0xc001c29b60070a20de,0x3042780262781262d8,0x105f150c7f043fd2bd,0x171106f150c013e171,0xa37b96e60005c4db00,0xc0084c41bc213105f1,0x91fd40e3f980021336,0xe4a104578037c93ea0,0xc46407878211c5058f,0x1ea0bc0234ed3003c3,0x8107e6025e0f525e1a,0x12f0211c07ff82f497,0x12f08c83fc0783740,0x2ef0211c5de041f860,0x70fe0bd30017784640,0x6b82f076800bdf8374,0x3e082025f00f5e0cf0,0xf8377c42106f001fb9,0x5193000af26d8013f,0x85f18f108db3003c0a,0xb31fcd04cd31ec3ff4,0x5e009464f8225196e6,0x85f04cc20a5f0237d9,0x72f8104cd21ec1334,0x66d0b79c1332ec2661,2]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 30 147 [0xde14de5d5bc9ffb7a7,0xbff44c949ff6e7f9fe,0xa14454d776898a899d,63]) (by decide+kernel)
def stopd6_1:=stops 56 [0x47f099882fb004ccb7,0x4cc41bc602665d9bf,0x60004ccdb37e8027c0,0x655e0e3e0004ce91b6,0x953448f50ca8c1c7d0,0x2a17b2f432a4af1ea1,0x57a8347f3c4012dc3,0x420e5f1004616e195b,0x8655a15e1959c5d865,0x80be95ea111fd41e3f,0xc2fa88219e17d485f5,0x82f82fad0af9c17d2e,0xbe88378c05f4bb0be8,0xfb48db30002fa6d800,0x6ff04578e25217c002,0x8e3e0712209e5098fe,0x3938741bd1c7c3a092,0x8fc00e9e0e46013a78,0x8e0224e8726808d743,0xd005ce872380093a1c,0x1a04e860e4cac3a1c7,0x91a3808e2e803a1839,0xe8f62bd8e2f803a283,0x64d00098dd1bc084c6,0x4d003a79591c04e9e5,0x2e75591c04b9d56]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 25 149 [0xde1d5b787f5bc3b787,0xed59bf61c289250ede,0x17001845602e1]) (by decide+kernel)
def stopd6_2:=stops 56 [0x35dd563f173aac111c,0xbaac9a0275581229a0,0x222c0013aac8b02065,0xa62f1d3c487e027558,0x99d2680b74ce8fc381,0x2ddd1ea2d3745e9a24,0x8d74768005bba37410,0xe921f84820ae8fc040,0x41073f011274913424,0x49d343d6712747c927,0x5e927420fcc049d1ea,0x4211c3049d1f20ff74,0x748c83fc03a3740127,0x47e0024ea923260012,0xe7e2e7490fc5c1057,0xa107e4e5ce8f95ce82,0x5ce842386173a3e573,0xcea92326002e748c80,0xae09d1dae87165e805,0xe83625f3a480913f01,0xc0820ae8f601e9d19e,0x82ba37820ae911e,0xa90be50a8fe277745f,0x1485f032dd243f0af,0x1d24378afee921f81,0x378b02209e749021bc,0x30ea11b6ea108]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 40 150 [0xfcdb00bc5b812c1236,0xeb870e5471828addbb,0xab0507ae41d5d70e1,0x5602e0402e045d8061,0xacdd70178017802581,0]) (by decide+kernel)
def stopd6_3:=stops 56 [0x8be3828427c0160c9f,0x8535c10e1852dc30a9,0x10d704185086b80041,0x30a5b8615a16e18544,0x3784ca20be50b8ff80,0xdb90004ca6e8013288,0x4f0cc5a13e6000994,0xe7d930c3eb90fc3311,0xd823838c3cc10fd861,0x10dbec1a12e4076c86,0xc3113252821879d8ec,0x111305d860444c002e,0x861e7d86343cfb0c44,0xd8a083ebb129cbbc1d,0x1d8a084687ca00a1b7,0x83b3436e400ec51190,0x13c0094a4ff60ab972,0x45852dd4323f8f944,0xc7f047092bc016149f,0x3a009f0038d106f286,0x1051c7b180038d36d4,0x55470a3b870624be04,0x8156292611a8e146f0,0xa0ab3d835e389f043,0x4b9360970aa976082,0x40970559e619f]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 29 157 [0x15a949529366d3ed29,0xb764ea948524dd7485,0x3454498]) (by decide+kernel)
def stopd6_4:=stops 56 [0x7c33e25127c0099c9f,0x251040ab39c4a22352,0x19f0aa93ea1f05593e,0x70b05593e2350aa93e,0xa9c2c9f041550559ce,0x10554af0aaa8849f0a,0x27c005549f0aa962bc,0x4f867c102acd70aa84,0xb13e19f044f89d4156,0x46a0ab35c4ea2f867c,0x40ab487b02ad217c08,0x2ac21ae00102acd70,0x15688d7e00ab27c1,0x17c1af1fc1568821ae,0x4f86bc1564f82ac4,0x78012a49f0d78be1af,0xd90001566e80055883,0xcc000559b60015710d,0x31fc8c62f80055d236,0x40c71ec16505596ea2,0x871c7a800818e37810,0x719e00b0e38dd045,0xb1c28ee1c1b12f8e1a,0x18a498012ac719e4a,0x1290be0070f27c10e2,0x41220dee020927c4,0x82621ba]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 45 161 [0x4af42b35a1acc82b31,0xa4452847d20a2a1a3a,0xa8a0ab6976c422d9ad,0xad3d050d151d253b66,0x3fe52]) (by decide+kernel)
def stopd6_5:=stops 56 [0xea894013e6000824db,0xccc14628fc001791c6,0x20a337400ccc1466e8,0x82f25e820bc97a002f,0x3a002f24e800bc97a6,0x4496e085125b85e421,0xa24213e005124f9a1,0xfc14690be040a31477,0x944e3ff005193e7111,0x83784a6009f051882f,0xdd90001466e800518,0x36cc000519b6001471,0x7f001591c6f00051d2,0x71e4fa8ac71e5da8a4,0xe3d116e0871e5ba8b4,0x6785ad217c0071e4f8,0xbb0b385ac9f00082d6,0x458e7e016b27c2d6a8,0xdb2f8005acb19e16b4,0x4b2ec2d60b12f42d60,0x886e800b5883782d61,0x13e60005acdb0016b,0xe28be0b7f4146f0894,0x96147705bc10a3b945,0x51bc16fbc28de0b7,0x2de90be1298a2f82de,0]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 33 178 [0x8e838956b19651f4bd,0x276da924ca34741c86,0x445ffd36852769]) (by decide+kernel)
def stopd6_6:=stops 56 [0xf3822dd4663fa8c47f,0xdb2f946e3fa8d47f1,0xf8f9d116ea391fc2de,0xa7789f35a8be16fc04,0x4f001f393ea3b1fc4,0xc95a5f05bcc13616f1,0xc4a65d894d47a5e894,0xb16ea411fd47e3f9c4,0x897917c00b124f9624,0x8af5218fe225145f0,0x44a689f112962bc44a,0x7774141fb37b90a2f8,0xbc58507ecee04283f6,0xf80141fb378d0a0fd9,0xa91c7f481fb2f948a3,0x5f420fd93ed03f64f,0xe8150147774a04f4ca,0x20898e14950b9c70a3,0xe91c28fa1b08e147c0,0x385264085163852543,0xa4c8e2a3851f425918,0x43b60c1c291a983070,0xa3e850264bed80870a,0x1bc83a0e148d057c70,0xd6fd05]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 48 187 [0x2f83480bf00be09d,0x113030402fc02f8030,0x94e694fa97a4c9e80c,0x4a4681ffd206100600,0x1865a949b03080300,0x7fd2ff818801860188,0x3183a03140314]) (by decide+kernel)
def stopd6_7:=stops 56 [0x5e8385239d050264de,0xe148d741838523440,0x7175d010e1487057fa,0xc292a0978e147d1194,0x292a04f070a4a81681,0xa49866a38be040811c,0x14937a1c28ee3c0870,0xa3e880e3851f40860e,0x1c292ab03851f59070,0xc2922043070a4c810c,0x29321838b0a4a810c1,0x932343070a4c860e44,0x1a003070a46860ebc2,0xd02e470a3e060e1411,0x81401c292a0718e147,0x141c292a045070a4a,0x8b1c28fa005070a428,0x716149520043852545,0x8e147d203438523480,0x70a3e90001c291a0b4,0x541c28f2a83851f518,0x10e15712a0598e1475,0xe14110e000870a438,0x70a4a81050c70a4a81,0x4517c14b1c28fa0590,0x38b8a2fa70e147d0e4,0xac03851dc2151c28fa,0xde0f880146f181c28f,0x50264]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 65 199 [0xcaff850d0852469249,0xebda47dab8f201507f,0x2a854744ffbfead69,0xb44a56bd0da1434234,0x735557491a2a2ab4ad,0x34d54719ffa6d27a2f,0xf498a2]) (by decide+kernel)
def stopd6_8:=stops 56 [0x70a46a4001c291c,0x820978e3cc5d238bb3,0x81a638eb0012f1c6d,0x7a07243e80034c7196,0x1a070846806804c9b,0x182f071f03930038db,0x803c04c9b6f07243e8,0x65b919c7f00f070846,0x261c7b0017593e085d,0x4b75248fe0130e3781,0xda38f60058d27c1163,0xc8e2ec00bb471bc085,0x85c71b60842e38f338,0xbf1c678ac400e33c00,0x2c793e0021a38de001,0x29a38db000c11c6f00,0x47243e80066471b600,0x8264dbe00811c6d820,0x8c800408e108d00040,0x2c8801c6d800408e88,0x33c0301c6e826038f5,0xe4c800e0e899e03d0e,0x2460320e36c1041460,0x88123071b617f04307,0xac0c1c918c1c1893e,0x9a6c0e3e6c0e0c49f4,0xc34238b9b01a11c7c8,0xac0e3a]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 36 210 [0xd806d006c93406c092,0xb36581b4570364ae06,0xb695d9606e05037029,0x80374481ba2531492d,0x95690378037]) (by decide+kernel)
def stopd6_9:=stops 56 [0x36c0581c6dd81c58eb,0x430f3183921f560704,0x244c810c1779e65930,0x444c00218391304307,0x4489f01838db043070,0x8798c1c8822260060e,0x8c71778060e3cc60e6,0x7c400c36c60e107d06,0xa30038db00301326d8,0x3070846800e1359b61,0x74446640018391900,0x9460e3ccb2a38bb003,0x17238d9040b91c7c85,0xc7223cc1038c71e600,0xbbcbb000e31c6d838,0x5007217007243ea0,0xc2cf0071b671b1c5d8,0xc85f08038db802192e,0x1c7d402cb9760200e2,0xc9b70016238f9800db,0x119010070846804004,0x71e71800e36c0401d1,0x86d800688e36c10344,0x1c6d941c90fa0688e0,0x41c20fa2cc8e2ef814,0xa0264db0f880286d9,0x507084681660071b60,0]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 38 203 [0x300630806305ff0104,0x63006300e000df006,0x318070007095d80df0,0x72007184071007080,0x81c657363d207111e4,0x716881ca3ffb40e42b,0x72802]) (by decide+kernel)
def stopd6_10:=stops 56 [0x50744466400283919,0xd63951c5da01c90fa0,0x163ac72e38bb8c0871,0x63438db4039a1b7187,0xa01d08db001691c6dc,0xcf98c3b91f5181325d,0x5e5d8e0ab973187055,0x3844e5d837c7176389,0x60a5a838f3a80871e6,0xc6dd41c88f3a838b1e,0x1c79d406f8e3cc0541,0x39e7507102cf338ed4,0xcd97602a0e34ea0e11,0x38f8e2ec724b87d0e2,0xfa1c4b12ec71674bb,0x44f8239097a0db1d7,0x593c85d899d217c54b,0xf850c5de5d8252593e,0x487d1c8d217c005de4,0x3485f641c90fa0a18e,0xc7243e85e23921f41b,0x3920437800e486f167,0x3042192dc1082c71f2,0x71e608b425b825438f,0x6849f1c1a52dc1074c,1]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 53 210 [0xd039c740e600e61252,0x80e803d259eac0e73,0xf3740e92d018ccc063,0x2d018ccc063080ea33,0xa07416da03189740eb,0x7680760581d801d25,0x70077807711f1e0768,0x3ffb4a407]) (by decide+kernel)
def stopd6_11:=stops 56 [0xf8e15693e003a638db,0x464faa2d19760c91c4,0x10c93e0a110c977c0b,0xbe0a871b6004324ff0,0x9fe00a11c6d805438d,0x86f0006d8e3780165c,0x1b60016238dd06d8e0,0x8471767251fc0052c7,0x8bb5268fe25d1c5f09,0xe2209e1c2f32f89663,0x8487c49f301f126c3,0x49f0038127c015349f,0x3a11b63a10837a1026,0x46c71b60050a38db30,0x149e4f8008d8e34c00,0xf99262f80169471b60,0x4c6f022098f6044a62,0x8097c41304378010,0x8b4e0881ce5a764579,0xd39d90ff4af19b902f,0xf4105c41127382203f,0x872021b3d446e21b2,0x201ab3781100d59ec,0xc0812e3993cd4a23d8,0x1cf2ed4a63f825d217,0x12e]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 34 185 [0xa01c0574a6d2b758ed,0x3c4481b02501e001c,0x6321b01e201e04363a,0x1bb03c803c886d6a40,0x7bb7181e46b]) (by decide+kernel)
def stopd6_12:=stops 56 [0x99039397a0972140fa,0x304bd82ec1025c1027,0x5d825e81740812e30f,0x79825c1c65d825d4aa,0xb60978088f30409780,0xd8204b943cc0025e01,0x6801025cf300097286,0xb9775012e59c604b97,0x12f81025ee1e60b304,0x52f45ea1b12f812e1b,0x527c5ea7272f4d7a2f,0x4ba43d85ea109f002f,0xe43cc1025c28679820,0x10d7000812e6b8204b,0x74410d752b8fe0812e,0x82843781100829ec09,0xa20881ce2516457900,0xaab22bc2aa40d2ec4,0x82aa40e70aa8384af,0xb867c1c24f867d913e,0x27c4ea409f0cf82206,0xa49f11a83849f11ab2,0x1564f8211a9035c81b,0x23193e1af204f8a34,0x4f883591761b5645d9,0x487e0a35913e20f64,0x4018e90fc0989]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 42 243 [0x6842868a88a8842893,0x5526414434356db1cc,0x6bec5efb65afb7beb5,0x2d63d63b79fbede]) (by decide+kernel)
def stopd6_13:=stops 56 [0x3b6c921dc4010690f6,0xc089485f32044a43b8,0x21bc904da5f07f5217,0x316476904810de0041,0x9da131640893b43b61,0x2044831ced0edb2063,0x22418e5e88dc18e5eb,0xa3c18e5e89bc18e5e8,0x8031cdd200c7447a8,0x1208339c8031c21ba0,0x1db6410cf1518fec81,0x95ec896a4f96a5913e,0x448433c54637b2151,0x7b22d597640f645db2,0xb23fb218e95e5ad645,0xf0262c921f8a5b1fd4,0x17cc818e90fc098a42,0x90be64083487b07752,0x20e6cbe1b1a42f8106,0xbe649021bc01924379,0x72f43ba1312f590404,0x86e80098b237426226,0xcbd2d7831cbd098b20,0x1ba019031cdd2d8831,0x1cbd340c72f59031c2,0x18e109d000c7274003,0]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 45 255 [0x58c28ad8d117d210a2,0x68b2c4687ff4a8e92b,0x2d17d21a2a0e522c28,0x1abae9447ff48beb5]) (by decide+kernel)
def stopd6_14:=stops 56 [0xcb764a5d2f5906ccbe,0xc02ec3ba7292ed912d,0x642772f8007749f0ee,0x89f144b22dce42c8bd,0x899cbb52fb227ca96c,0x64a612f5904e4be395,0x4b764a652ed4c6c8bb,0xb22f86c65af27d9104,0x61b22dc92ec8bd25c,0xa3fa99c7f2d88e6c9f,0x9f049b227d9622f8e5,0x40b92f59502f81cec8,0xe93e0f1644fa9a47f6,0x455913e0af645bb204,0xbc7f5358fe239644f8,0x645daa645dd4645b9c,0xdf0644f822d913e0a1,0xc8417cc829e5dce645,0xca9176619176ca217a,0x3784f2009f00c8219e,0x510dd900191ba01908,0x195236cc00646d806,0x5368fe]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 46 268 [0x38d7a1fd44cf421445,0xa43a4143ffa1c9a8,0xf758f58dd2a280a405,0x29e8393a3ffa1de87f,0x15e83ea1c8]) (by decide+kernel)
def stopd6_15:=stops 56 [0x3b60880441c81cc4b7,0x44096a6b96a411035c,0x1cc4e70ed822091260,0x9b207d29bc813e088,0x81ec20d04d903e836a,0xbc20f04d9037a6026c,0x448384ee146826c81,0xd903781026c81ec09b,0xa40f304d90086f0004,0xdb10786d481b73036,0x986d44de5d8a3436a4,0x60036a40db041b5207,0xcc106903cc36a4021b,0x120e13ac51a20d206d,0x207988341125d88341,0x81b620d2088f30420d,0x6b883e61035c00834,0x7cc0448384e7146cc2,0x782249f10782241c26,0xe4111ae20f0440d710,0x41c2738a3411035c41,0x95e0890708433c1022,0x97610707097c2a3070,0x97631d07095e40f070,0x24220f381c25d9a0da,0x760880225224c08802,0x388fe00b664f96ce01,0x822408939c11388be5,0x4982249f5c0890867,0x893810cf]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 16 275 [0x50d7b20decbd97bf79,0x1135b4a6d8]) (by decide+kernel)
def stopd6_16:=stops 56 [0xdc1120b92f411340be,0xfc22a08927c15e0892,0x892c73d404496ea731,0x2521dc0811210cf040,0x8927c1420892ec102,0x92c758224b0433c116,0xec08b0449633c14208,0x990083843781100839,0x640f2010db0440f207,0x96b411039c1102d59e,0x44063a7387f463a4f,0x65e89e44de4fa9d45f,0x4fa9e47f53b8fe40e6,0xd104f09e4d13e1fd68,0x939997a27914897c1f,0xb14793e73513693e27,0x1fc11cdcb753d8fe19,0x23b445b8211d96e739,0x3e8910c47e0011d93e,0x488f6044311ec43114,0xcea7d1fc010c46f10c,0xcf2da902dc1de0881,0x33c1100699ce0ef004,0xe708582207380200d3,0x3e09325d93e0880234,0x24c46e4f92ec21]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 10 277 [0x16da8288286ad8d0fb]) (by decide+kernel)
def stopd6_17:=stops 56 [0x7c008dc9f07388dc9f,0xb824c52640d711b842,0x70439035c126087206,0xc80435c0021c81ae0e,0x2088d704982206b821,0xd9c2f41ce0881ae093,0x831fd5023fa9fc7f39,0x1ce902dc3d20881cea,0x2fe0881ce0d70440e7,0x5b82b040e7201a12f4,0x796e4930e793e08e7a,0xe793e1cf445b820e,0xbc428223d8110a07b0,0x1ea08802e4f5004281,0x5d80200b9374802e51,0x2083900f3977008a6,0xb7084f802db93e0014,0xae40b725b914c213e5,0xb822009d35c1e20881,0xe0a92010d7000a9206,0xb96e08e7e5b87fc813,0x17b93e2f7445b8217,0x150440d7000af206b8,0xe411035c22a4111ae1,0x50a3f80044012a8388,0x23a096ea871fd]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 11 243 [0x642046410464204602,0xb76eff04]) (by decide+kernel)
def stopd6_18:=stops 56 [0x4816ea891fc11d0cb7,0xcf1811039d5163f9d1,0x3917c5711fc11017c9,0x2dd51a3f900ab97a4,0xe08e8e5baa3c7f24d9,0xba22dc107dcb73a48f,0x706f902dc007dc9f0f,0x88fe02a1035c8089cb,0x717d902dc97a40b754,0x81e6095103cc812c4b,0x6b822c11035c10284,0xa79e7381103cf8022,0x68738e7c11039c110,0x481116000882445811,0x3667b02201013d8110,0x881ae088082cf50440,0xee7b0e8411035c5fa0,0x1393d8108ccb704404,0x440f3044052a7a8220,0x9b2dc11019c9e61f30,0xa4116e0897240f6041,0x6088443d4110107b08,0x883822148f3300881e,0x35c4520011ae001100,0x110108b0004233]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 21 248 [0xb7eed8fb0468204682,0x11c011b23eb81fa7b,0x8e8ec11e011d011c,0x8e]) (by decide+kernel)
def stopd6_19:=stops 56 [0x8844456400044115,0x885244cc000441130,0x217f8435c10bfcb700,0x897e40b70419b086b8,0x4209b207d2a04d903e,0x6c81bc08b04d903781,0xa206d822d51036f802,0x544021b60151036f82,0x28481b7c014240db,0xe2ff4410d70cda22dc,0x3f3880436c3368821a,0x21bc233084f88a421,0xc10086d908810dd202,0xe0023a40d70041327c,0x413c003364f9010893,0x8a69136229a44f88a4,0xdb304291b6015264f8,0x6b801fc93e60012a4,0x226007f348db0011b2,0x5f101d197c00236429,0x823a407467b104c746,0xbb0cd8584be201612f,0xb084f89547b12a866c,0xb290086b9d34213e74,0x960bfc9f17f866c9f0,0x12a90086d900b08437,0x66c2c210de]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 33 286 [0x4192ab95b4ab6498d7,0x8ade5ae4d6cad959c4,0xbe6c14556caeee8d6c,0x749cd0d055]) (by decide+kernel)
def stopd6_20:=stops 56 [0x255084d895433610db,0x27ce9e109fdc4021b6,0x39e7681098cf3004c1,0x335c12a54b7042630a,0x8be04263086b800426,0xaf54c8fea971fc1db8,0xbe076834caf07783b4,0x9f0768434be0768404,0xaf0f483b4af04983b4,0xbd07686ccbe06b83b4,0xbb20a9d44bb076aa6c,0x2bcb70041527c82b00,0xd4cbb54e83b49f0768,0xa0b92f41db40be2609,0xa0ed27c1da09d27c1d,0x3faa7c7f076d42dc22,0x2c558f6047552dd542,0x5b83bc15639d5463f8,0x63d81034eb1ce5b5ac,0x8f600301ac6f02180d,0x37800436b1bc0821b5,0x213e00b764f8436b04,0x358de040c1ac7b16ec,0xd635c1835821bc0018,0x58d7043d6086b80043,0x51fc10ceeb1ec09305,0xaa]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 8 289 [0x90494049401041a2a2,0x66]) (by decide+kernel)
def stopd6_21:=stops 56 [0x38e76b16e1e90558e7,0x3d811d5cb706b82ac7,0x62ec102e6b1ea0a856,0xde8427c016f49f0f3d,0x2a6b1ae0ab0274d72,0x8eb25b82a6b0435c0,0x70475b2dc22a0ab1ae,0xf6b16eaa71fc1bf58b,0x9823ae96e2fbac5b92,0x3d810406b1ec08eba5,0xb1ec095525b82261d6,0xc6b82105d63d4106ce,0xad2dc12aacb717e82a,0x1d28435c10e94b704a,0x6c6ca3d8e946ca5d82,0xe0d9421363a51b2843,0x8f838228fc7c0a3147,0x502810a7e027c18525,0x798a3e810650292c,0xdf0c28fa040f314772,0x5c30a3d83d60851dc1,0x50214ee06186147b09,0x830a498d0a0429bc08,0x30c14937a0c28ee3c0,0xe18a2f85b20831dc08,0x938614774e0c28fa0,0x43a28be]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 14 150 [0x940093809319f9e92,0x9602c009419f9e0938,0x7f]) (by decide+kernel)
def stopd6_22:=stops 56 [0xd041821a77600c28ee,0x7e02079be3b482ef8b,0x33f0b7e18bd7c1827e,0xfa5bf05197af827e0a,0x44be2f5f099cbd2df8,0x28cb1da09f028ced1,0xf06487e007c0a3375f,0x5e3e6490fc0c3eb2f5,0xd1f58fac87d65ebe48,0x6ebe640893b43baf8b,0xe097af990437403e64,0x86f89d1009a7c7abe2,0x31f0c5ebe0c0db3f0b,0xc1374ebef8bd18f8fa,0xf8bd7c1c1086e807c1,0x3bc7a9a7c0833d4606,0x8ec25ebe0c20fc7c08,0xf5f082f03bef831f21,0x88225e877df1727611,0xad963b413e0ad9daf,0x13e1829daf898a5ebe,0x49449a18bd7c23d2f4,0x25efa7c18ed3c09f06,0x2886827c18624af883,0x8868004f8321a01f06,0x9f060]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 37 297 [0x385150d1d089650e25,0x7e9fe50abfc6840590,0xb20d1d0710ee8717,0x7a145e90515]) (by decide+kernel)
def stopd6_23:=stops 56 [0xd234862f413e0c912c,0xe97b39f063e5f070cb,0xc3212f703e0c76be10,0x1f06108e187c18f90,0x1f064640061909ba,0xf224d1f403e0d49193,0x7c5e9e04f8f53cf8a1,0x2f5f642f401e7c6efa,0xc3111ea09f0c3d6c3e,0xf5b027c76807c30dd7,0x7c4eb600f8cd054be2,0x13e28768345f17a0f1,0xcd00f8a1baf8a163b4,0x3e2f413e487e007c50,0xd0009f1da0013e376d,0xd3b413e086e8004f8c,0xdf13af83a65e827c0c,0xc4eaa7c5caa7c5e859,0x1f1633403e2c76f07,0x22374296f8bd2348fa,0xd9cf8b97c8821ba01f,0xc8c847dc0f8bd7cd0b,0x3e106e3e845e987c5,0]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 94 311 [0xf567ffa02c89fd3fcb,0x10d1d0951080b2094f,0xa2f48b3050d152514d,0xe28a31a0e1519b10a1,0x908ab1b617a3614946,0x318aba9a3a12abfc05,0x8405903dff1a16bfc6,0x8446ff1a3a23cc346c,0x88b0775ff870abfc68,0x1a88b11b761de]) (by decide+kernel)
def stopd6_24:=stops 56 [0x1b26003e36400c849d,0x11ba10900f8dd00fa9,0x54082f82caf8bd00fa,0xca0a9e7a91ac3283d,0x3283b29f27630ca0f9,0x417aa28178194503f0,0xaa0bd00a01466e92dd,0x8c7d417a194243f0b8,0xed64a121f831f645e,0x10dd00c941bac8112a,0x6a09d1009a507ab250,0x81b6a0fc50767274b8,0xe0843740280e09ba1,0x35178f534083507aa8,0xdf0ca0f90ca041f808,0xe54082f030cf541f21,0xa82f467aa0b90efa82,0xa021ba15b51f0dd208,0x50ca0fc1b3a82f42b6,0xc3283d44ae1941ea0e,0x830d417a257505a830,0x74d280429ba0c3505a,0x17a4c5505e80500853,0x19424a23d505e95443,0x9fa82f7d0650769e04,0x23f0ca0ed1]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 48 346 [0xa88b1076a22c46dd87,0x5050d157d2d106366d,0xc18ff258cb58288b2f,0x4574ff344ff01705ec,0x14341d38714ee853a3,0x2c8]) (by decide+kernel)
def stopd6_25:=stops 56 [0x6821941ba3070ca0dd,0x410650312520ca82f4,0xf400650510d3b4862f,0x283d4612a0bd263a82,0x3283b6a06507a8a5c3,0x221a00106508682cc,0x697a083284896020ca,0xc1941f2a03865e8623,0x8d0d417a194053cf99,0xf4ed6a0bd093865076,0x507ce00ca0ed10ea82,0xca0221a194523e4c06,0x50211c237800c6e800,0x149193000328464006,0x27c1ca194044700065,0x76d1fc616109f0030b,0x6e9800a0db00a041bc,0xba4c95010dd004c950,0xe8c2d40437400c2d41,0x2d48d6a0bd2659a506,0x283754153cb5235a8,0x83b2972763505c932c,0x41ea7a0283e4aa23ea,0x803ca0ddf4a0bd3c09,0x5e8d05413a307504e,0x128187ad85]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 27 298 [0x87761c3abbffd05882,0xb200b180b209c16313,0x1661d05942ba7f9a0,0x59c2941660165]) (by decide+kernel)
def stopd6_26:=stops 56 [0xe32f4ed23e805030dd,0x5009d2741e2a09d500,0xb5057a82f4566a0b5,0x72a09d08aa827415ea,0x16b19417a800283744,0xed4505ad4505e8a5d4,0x10dd000941baaaf505,0x81d393a167504e8250,0x413a0a1505caa505ca,0x3748da3ef0504e822d,0xaa0bd508821ba01422,0xbd5014f2e67282e4ed,0x80506e9a5010dd50d0,0x101a82f424ea0bd0c6,0x86ee0505e8051f0dd,0x2f54522e4c282e545e,0xa0219a01404375442,0x11bc013a46f00a0dd0,0x1b260028374028106e,0x506e805148d930014,0x1d505e805108dd0848,0x742e6a021bab1417a1,0x595417ab14043]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 49 354 [0x73fdd2ba53fc939fe5,0xf82d202d002d202d02,0x3fcd3fdd4a74ff2ba7,0xf82d602d41fee9d15d,0xff29d02da1fe0b607,0x5b405b03fca57416e,0x77d05b8]) (by decide+kernel)
def stopd6_27:=stops 56 [0xee041d02f81e740ba,0x3503783502c77020d4,0x418b8e76b22e397a00,0xbb3b78f608312dce70,0x82f81e690be0ee8a64,0xc24bb079931cbb0798,0x66d82cc1e618eb0798,0xf32ee303ccbb40001e,0x2e4f80079dc36c1660,0x795623f905c213e008,0xb30001e66d80079883,0x998609f9f8001e748d,0x85e5917a08304fcee1,0x41790c7685e42b65e,0xd821448639c309dcbe,0x1ce18e22579dbc1465,0x7e04c43243f0117143,0xec1811290ee0c0c748,0x4be0f5a42f8402c921,0x1921bc192163b92021,0x22418e76864810de00,0x47712dc2b60c72f430,0x9176c8b925e9dc4776,0x6ed917ac867a5d877d,0x1fc4020c32dd5663f8,0x1009a0429aeab5]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 29 270 [0x913b416f2d05bc2565,0xdb976e582527b71805,0xabb72fab4096009585,0xffc05207ff43]) (by decide+kernel)
def stopd6_28:=stops 56 [0x10419224c0831704e7,0x21c32dc10655b9ce20,0x60852f83d60db2f840,0xdb086f000c0db3781b,0x618e70618704b70c0,0x7c1065d820c417c086,0xc1065b820c67a5d87,0x1a4498d020c10a6b83,0x32dc1061c32dc10604,0x5de00c08339c43a08,0x6064f8218196e3038,0x20cd73b99a0419ae0,0x55c8fe16904196e80d,0xd82041a43daa020cb7,0x16e0830a7977381065,0xcb734083086b820da,0xf0435f0020cb755d82,0xb300832eceea3f820e,0x4f800418433c10748b,0x336c0020c41bc77500,0xcb700083a46d980008,0x1ae1730418435d6020,0x20ee0f5882796020c2,0x847c3783161077020c,0x831724ed0c2021bc1,0x77c3163ac1077c31d6,0xdf0c10db0ef86f86d8,1]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 16 368 [0xfc05233cc05200521d,0xcf588b1267ccfd881f,0x75d78]) (by decide+kernel)
def stopd6_29:=stops 56 [0x30cf4b1d60830cf4eb,0x27d57a2f820c41139c,0x47f55f862bc6ce15b,0x1039431dc006ce4fab,0x40e50c6f03943163b8,0x6ec31da001ca18de3,0x1820c738012b8635c1,0x30e196e0c30c58e706,0x618d7061896c31ce0c,0xdd97a4c504293e0018,0x830c116e003764e820,0x6e0c32c5b82941865b,0x2d96e001864f830d11,0x6192e0c30b196e0c31,0x9ddc7f000810a67800,0x7da02149f005810a67,0x8ef257ab0c7f840852,0x9c106c4770226695e0,0x96e087da57820c12f3,0x19195e3edbc5b9a1f6,0xe083263981064c7702,0x448324498102dc31c,0x1ce68ef65be02418e7,0x8106056a44981085c3,0xc005c190b00b830843,0x29a18cf00b835242c,0]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 25 368 [0x1980a41fff4e9060a2,0x1dfe0290e80a43a029,0x3bb0a2d3969cabe7]) (by decide+kernel)
def stopd6_30:=stops 56 [0x12608319e0010e18cf,0x31c1087039c10633c,0x3523885980018e2160,0x2bc11df4af5628fe00,0x19933c0133c9f0477f,0xd0d897c183625f000c,0xd24497a47111e97a23,0x623d084f8011e93e23,0x796e3efb85da01f797,0x2818063e46be3e9a1f,0xc7a826018e5601ae1f,0x51233c0a00648cd300,0x923007831442cf020c,0xeb4078d0644d01e041,0x8eb3d5031e68030744,0x759e041ae2460b33c1,0x1c01e0419070c1d1b8,0xcf020c91263c083044,0x836448cf020a18648,0x1e8319e0830fd4e73c,0xf418362777a0c10cf0,0x3c00cfc9f19fab1cbd,0x47e5cb0c678011f863,0x18a054d0b3c08627c,0x9f0c1892f88e6189f0,0x8620e0036433c83210,0x830c088380041]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 55 309 [0x41720172083bbbfeff,0xea02e802e63a505ccf,0xbb9e82e802ec00b202,0x17a0a0ba80bc80bc00,0x74176017a0177017b0,0x1d05dc04f404f005e0,0x5e405f0741780173,0x5f405e805f005f405f,0x804fc05f805ec04f80,0x140017f0a0bf85059,0x141]) (by decide+kernel)
def stopd6_31:=stops 56 [0x20c31224c0af0418e7,0xc0a3a476810618918,0x302e4edc01861ce083,0xa0063ac1060719ce08,0xb30c75a06c003216a,0x604e99e0f10418cf6c,0x61087000548633c10,0x6a485b630003216d80,0x633c22a08319ed800,0x18cf040d10c7388e41,0x18cfe018a19e001a2,0x2886800c50421c0b30,0x885800c52221b20006,0x3f800c529216600062,0x10615a9ceacb1fd592,0x56797aacd1fc3722f8,0x5c00c249f5688fe309,0x1ce0df0c578014b863,0xe5e5bd40c58e7a8083,0x80df0c73d456996f50,0x15031af503102ce7a,0x8af0c59b2bc97a18af,0xd70db0c59d2bc5f61,0x42c930294106489318,0x887000419221c0832,0x74ce70168319e08324,0x1060d29ce0830]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 30 382 [0x6dd31b566ddb3c62,0x604360c0090138360c,0xc1052acdd2a2fd1c60,0x9cb03067a0c000c100,0xe1]) (by decide+kernel)
def stopd6_32:=stops 56 [0xf040a10c75825418eb,0xe7e008319e08b0418c,0x443b412a0c71825418,0x20d48eb300831d6083,0x830843810684738,0x834443640004190d,0x835242cc0004190b0,0x8320e1270018cf00,0xc7380041a120e1090,0x433c10394304439602,0x20e1730418220f8030,0x20c901c2932c04182,0x8306ccee041820277,0xbf410633c1061059da,0x8309dcee1d0820c678,0x41827277020e195e0,0x3e60831d60830a54ed,0x44b90c77020c3393ac,0xd7381063acf0608af0,0x1d60150633c1060a79,0x62c75805418cb00a83,0x9200319e18b523acc0,0xc590b0018b084381,0x5a10cf0018b5242cc0,0x31d60e50c58221c185,0x831d7c150633d50284,0x5f00c67f05418cbe0a,0x38658af04]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 41 387 [0xfbfc80471db3c624d3,0x42869c339674c4e9af,0xe5b2b374d6bb62c428,0x50d3a6fa76c36e59da,0x6cc14dd869cb1]) (by decide+kernel)
def stopd6_33:=stops 56 [0xe0c14f2c75ce0c58eb,0x2f44ba1c32f830974b,0x27cb9a1c32f4f0a1c3,0x5225f4e0c10db0e184,0x33c397a34314897c18,0xe1852277001a193e34,0x180df0db0c7892f824,0x7a21d17997c185e65f,0x3e21d2e797a78b10e9,0xdbc0185e677087421,0x60633c3420867980c1,0x980d48db0d0841bc01,0x6001e34db38998006d,0x302d50b301a11b6,0x46c31ae005ae18d73,0x309a46d8056ad236c0,0xd4913002d70d491300,0xb059800d490b0011b0,0x21b6b01ca18dedc18b,0xd38837834e20bedc18,0x883782bfd034e6df40,0x4cf3300034e6d800d3,0x3106f044c417c7a604,0x66d9017a044cdde811,0xf857fa044cdbe87822,0x14918adc517dd05ce4,0x8172113c45d1e04113,0x44d]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 38 397 [0xfa2aa42cd5881ffdd2,0x2c9ca46cd98dbe10e5,0x60a29d148a54520c52,0x676d53a95749595e92]) (by decide+kernel)
def stopd6_34:=stops 56 [0x1e0899b6781044cf3,0xa0022620de002e727c,0x980011336e4000899b,0x65dcc1f496f306c25e,0x49d3d30516798ae451,0x1473821b08a3b7a0d8,0xb73c085162923043e9,0xc35f617449d12c8524,0x7f609642926bec12c8,0x16e5d114e0fcd81d92,0x60c35f61e986b85266,0x8149986bec1d493fb2,0x7b30417db26106cd7d,0xd597615f985dcc1a29,0xe93041bd303c25bcc1,0xa4c1a29ba405e930dd,0x6bf43d30d7e82b927f,0x66d857fa4c36fa4c18,0x4c35c9a3d09fe93075,0x88bee9303c26b974fa,0x2f2dd5b23fab5c7f99,0xda6262fa60404be981,0x2b6cbd981b32fa6262,0x985d53cc5725d52ee6,0x57300bb15ccc18799e,0x2b927c]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 18 195 [0x401931d75377548a6d,0x196019701960195019,0x199019801970]) (by decide+kernel)
def stopd6_35:=stops 56 [0xcbb56fcc27d5bb309f,0x9e7306175cf3173975,0xc0b5981ab2f8f4c173,0xcf4c28799e9900f398,0xd73d32e1e680f4c3c,0x60c35cf4c086b803d3,0xe602e4bd983021ae02,0x11fe60ad4b7980e32d,0xe4bea930b72a98feae,0x5cb30bb98ae32f6604,0xf3c89e3c9f98ae72ed,0x2ee6041cbe3ca9e4c9,0xb9910bd9814f2ee74c,0xf9908b79948bb3130b,0xc37404c106f009810c,0x130db013221bb2004,0x75748027c04ca46d98,0xb7013211ae1090130d,0x768427d5d6109f5930,0x593021ae1739810d75,0x5f26f60d149dd8209e,0xb03c24fece808cfd81,0xdb010a7087740a493f,0x29229c1b]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 27 408 [0xa1a10a2cc28a414521,0xe868868aabc7bc5d20,0x28e88]) (by decide+kernel)
def stopd6_36:=stops 56 [0x6041c51bc1490428e7,0xf6090451bdb270a36f,0x45d8584517db300a33,0x9bdb010a042a1c1cb1,0x41f60cd49f0a48a042,0xe4fecf428cfd87810a,0x467ec0430520fb080,0x7d8149042907d82d9,0xb02c228ded80883629,0xc1b48a37b6072c51b7,0xb7d800119e149045be,0xf63427f64e26c29288,0xb1ec3961492ef66027,0x4dec884e800a493e1c,0x4eec4c4f6c844fec30,0xf67a27f61e046bec60,0x111afb010c35f65827,0xa48235f62bbc9fd83,0x602c49dd8088366bec,0x7b029288d7d8af127f,0xb6072c9bd81cb0a49b,0x8de102be1bc0840a3b,0x6f740429c21dd043e2,0xf40850d14ed141e170,0x15f0428eb0af8a04c9,0x2be2be1b6]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 50 422 [0x51d1364c693e9f21a2,0x93e234471f05351350,0x744149f1a7a2cc618a,0x957851055d126149bb,0x7e48517d1d050d13ae,15]) (by decide+kernel)
def stopd6_37:=stops 56 [0x10a0f09ce0850eaceb,0x82b7146f740938a33c,0x141e137ba0210290ee,0x68a869017a02148688,0x8520fd066a4ff40428,0x60a41fa7a1467f43c0,0x28d2bcc2bfd0dbe808,0xfe808521615fe82813,0xead0b0af8a0f09b615,0x72e9f4042907e80850,0x9ee9889ee808507850,0xf40430d7e9909fe898,0xc517dd2d13fd01724e,0x2c28ee0421f14771e5,0xf8a378d087c51bc21f,0x77134cb0a70930010,0xe0629614e1263cc8a7,0x6f0374a0a3b883a28b,0x9c0dd15f0de06e9a14,0xbe3cd8a2f81ba2821,0xe1160448538498bb2e,0x9306fc5383b8d1214,0xa0568a708b020568a7,0x6029c1f80170a70871,0xc68538458f0214e126,0x860a70937a14e0ee3,0xa0a70871a1829c22c,0x5047087000429c21c0,0x81ee29c21c08]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 29 433 [0x369d7daa428e311062,0xbf54850d051c623b39,0x544214342ffeb925]) (by decide+kernel)
def stopd6_38:=stops 56 [0x214e10e042817ee10e,0x14e10e042be38438d0,0x4e0fc2c2be38438d16,0x383783b229c1bc0b11,0x538378f3a29c1bcd05,0x53837a10a706f080c,0x9c16214770223295eb,0x1dc08bb257820978a3,0x22473824c28e604985,0x43a92dc3b248b716c8,0x76415a5be02428e72,0x800b85216017081487,0x811e7caf0441f14771,0x3e0066a4f820d58a3b,0xa395030147c8cd421,0x280292334c051ea098,0x28290b3c08a0a48cf0,0x42913407810a48c01e,0xa828f33c7a12ed01e3,0x21571230599e14759e,0x141107007810a41cf0,0xa48cf020a18a48cf02,0xa33cf0764b73c0b20,0x80e109ff428219e03d,0x800430520e0320a33c,0xa043052460860a0883,0xd9185b82181471491d,1]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 54 440 [0xfc787050d574a4f95b,0x624f30374141ba139d,0x9983761d16d8378037,0xdd89d520de0540de,0xf0eb24a7581bc120df,0x3dea92837e037e141b,0xd6c1be01bd01c101c0,0x38403801d9c76f1dd]) (by decide+kernel)
def stopd6_39:=stops 56 [0x1db8060a39c60ea4b7,0x87020718a39c102e45,0x5c80050521a00a0814,0xc10eb451dc60014148,0x7c803b24f8215a8a39,0x8af042711477176c51,0x2a996f5010a39c1be2,0x5f628afa80df1473d4,0xc0868e28ee3d18a2f8,0xcf047a52f468e5851d,0x8ed0168519e2d90410,0x90a3acc02147582882,0xdb0008cf050851ce0a,0x21486800420521c2,0x21485800510521b20,0x14678005485216600,0x907084800429070938,0x219eb010a39c002842,0x3c10a08085438108ac,0xe1730428220f805043,0x47a51476ac0428220,0x7020808a3b812bd4af,0xc0841628ed041b3147,0x8bf410a33c10dac51d,0xbc11514af1d0821467,0x1da0827228ee363822,0x7587cc10a3ac10a545,0x433914]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 39 205 [0xbe00d12d0348034421,0xd9981a8037e01a6241,0xc301b7120df806a80c,0x1c401c501c401c301,0x95c1c601b801a601c5,0x80724071c0720ae0e3,0x806b8907080358072,0xdc80e]) (by decide+kernel)
def stopd6_40:=stops 56 [0x70764115e089aa28ee,0x75ce0428eb04107147,0xa3b83b258af0414f14,0x8427e7161475841cb0,0x23a8a2f8f4e28be0ec,0x70e4451f41071410de,0x6d9344013f3850436e,0x228be1d48427cc0af8,0x411410de2ee8a2f8f5,0x140993eb0087451dc2,0xc0160a33e10a086798,0xd9362db884e8b6c413,0xb844f84245b64f9816,0x2b7146f002aa93e2d,0x57b98006dc21028de0,0x88428db3000502651a,0x6e145d98002816a859,0xbcb04564f88ac10a4f,0x22b23b843744562021,0x4563f1086d91dc213a,0x3795f2109f1f88426c,0xde1b48a086f2c14085,0xcafdc2821b61611410,0x977cbb6c7ad2ec11ea,0xec08bbe5b955c7b2ab,0x1d21012f8103a531]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 65 459 [0x9aeb075748557201a0,0x10d107d7977cd121dc,0x931079efc9b6e9930d,0x7695559ec5930ab6e9,0x9ba155d69d1a6a2111,0xabab28ebead906ae95,0x159e5b4dd80582e8]) (by decide+kernel)
def stopd6_41:=stops 56 [0x9503a4f30748cdcbe,0xe580e936d6020749ae,0xd09f10fa42f95f63fe,0x58314b7062a62f843e,0x7241632dc4b648b708,0xe2b106296e0018a48d,0xe0c507596e16305696,0xbc24fabfc7f57e8f,0x96e782c65b8315816a,0x16e17f06296e0c50e8,0x1461ae302c65b896c6,0xc506896eb011fc003,0x1ce25b084f896cb16e,0x7062927cbd2f18314b,0xc0c2c65e83142c658e,0x2942c65b927c2c65ea,0x5b858cb15e082c6578,0x3084f800b193e1632c,0xa0c5086b8315217c16,0xc55458f3062aa2ec14,0x8a0a12c79831551660,0x14b1ae08b0629635c1,0x6086b800629635f803,0xf2882f8f5e30b70629,0x37440437883a20be2,0x1ba98be06e880867]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 29 473 [0xb74b3cc28ade63fa73,0x69ffe64547445598d,0x1bedd7cca828052]) (by decide+kernel)
def stopd6_42:=stops 56 [0x4be06e9a246bac147f,0x97c0dd3430d706e843,0x84f822f396e0dd09f,0xe8208678375217c5e7,0x374b0433c1baa8bb06,0x4f8375a11e0dd684f8,0x4e0f60499c1ec0dd58,0x1338378d26706f264,0x96e27b245b97a5c17c,0x8b82f8934706b921b6,0x435c1bcd015ae0d73d,0x49704f80086b8378d0,0xb9a60e0d504c1c1ea3,0xe0be0d8b82f8f34706,0x60db4b713d8c2dc312,0x6f097dc13e31a3835c,0x7a0027ee0de3413f70,0x5f93e27b2c5b8224b9,0xc9ae4f89ec213e27b0,0xee91c1bc25b485f03d,0x139485f2405fb83781,0x7ad23837884291c1bc,0xbc93e38378d24706f1,0x7079a408e0de0091c1,0x4d1c19e0a13835c12a,0]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 45 479 [0xad5f3cdeb3c287326f,0xb7a74e55caad9d1575,0x2d676dae6b76d28295,0xaed55c682885282ad9,0x306efda2a]) (by decide+kernel)
def stopd6_43:=stops 56 [0x13e1a5705bac04e0d7,0x1d79760c9704f9ecc2,0x2c75e4f828475e5daa,0xdf026c93e3af084f82,0xc1b6a91383cf82a706,0xa1706d8054e0db34a9,0xd0b3833c6da58b7e00,0x706d84706f0db4213e,0xc1bcd160e4fac44e0d,0x8e0db584ac27c4bad1,0x71ff1242f8f6a3fee5,0xc005ba4f836f117c7b,0xa5f180188db018841b,0x84767e1ce7117d88e5,0x11d9ed8847650fa258,0x4766f6211da23d8162,0x47b93d961788be0188,0x1b88be058899a7702c,0xb11eecee587e22796,0x7e202588f82588a1f0,0x911e8089623d0112c4,0x962bc7a1a2588f4258,0xf8258821b800962370,0xf01023f11f808fc450,0x8fc46e023f1163]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 54 487 [0x1487ffdfb59dd2f62,0xef0faacf4d32efaacf,0xa5202c0d4df76dd70a,0xea754e91a2a5226bba,0x49b49a494ba49c9214,10]) (by decide+kernel)
def stopd6_44:=stops 56 [0x3e8d62287d02c450fa,0x810da0188a1b403114,0x831163e9002c47d622,0x5d200188da406b11b4,0xb11bd88f6a5f46c4,0x3d883a65d02c410de0,0x70c44f2ac45d059f11,0x8bac48821bd88f6e5f,0xf842b88bac4d0be9d8,0x3c6311742dd1fb0622,0x49e01885ba6f2c4401,0x8a21b92006237000b7,0xe2bbc45d180188da01,0xb151fc11ef4b75898f,0x8fe2e9084f8017493e,0x412f35cf7e109f58b,0xf4410d70412f086b80,0xf8025e5b84bda16e12,0xed400ef247c823e095,0xd41de0891ca0ef0448,0xd07792bc7a83bcd123,0x77820479da0ef0048c,0xef047583bc0023ccd0,0xbc0196801de68db400,0x1003]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 65 494 [0xa94bd11512bb49d36d,0xa934d4a6d7fe924b51,0xa5d5a75290a6a75d4e,0xe9d5243492a7fe93a4,0x37fe914852468a917f,0x9249524ea]) (by decide+kernel)
def stopd6_45:=stops 56 [0x77ce2ed6323f9f0c7b,0x5783bc42a5d915c7f0,0x1f600ce58d8fe0efc0,0x20ce07780106783bc,0x44336403bc019a0ef0,0x747f300ef006583bc0,0xd317499e08f8a57ac,0xc034cbb58f834cbe00,0x40d3086780040d333c,0x9976b211ff8034c8f0,0xec00d32bd6463fce06,0x6e80069883781a620b,0x9c600034cdb90001a6,0x1a620cf07d800699,0x8000d33340034c419c,0x34ccb000d38866c,0x71f964a3f8ec5a13e6,0x12d088a0044b4262b2,0xe82247a8af4917a80d,0xa4b4343d4917b4b515,0x1a011e5119c04b41e,0x2f7823cbd15e823cbd,0xfa3e3942ec57a50bb,0x504234393285de8282,0x51191c980286d80d0,0x402bd2ee400d]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 56 501 [0x9ef7fe924a41f70929,0x28ef1bffa75483f046,0x9477929360fc894739,0x7e82a4bb9493ada7fe,0x42aa920fd1740fd890,0x5abd5bdef515151cd2,0x3f846d]) (by decide+kernel)
def stopd6_46:=stops 56 [0x1748343436d017bcbb,0xa4faca47f35c8ffa39,0xed084f8af4213e0057,0xf923f2cac7f3648fe5,0xda040264fa102dd2f8,0xe9bc00f924f0059693,0x740681009946800816,0x19a00177a0d51c9c42,0x20fc3e59c2f4003e4e,0x320013e70423809f38,0x9f05e978600027ce2,0xf3c5f12dc01e07c99e,0x7ccf0078316679b2c7,0xc2dc003e4619e03d02,0x7c91e006062ccf2f88,0xc31ed0b73e68fc0f10,0x837831e20bec018f2d,0x9f300031e6d800c78,0x446780040f933d65e0,0xc882fa703e4bb000f9,0x7c88378c03e4bb07,0x1f220ce30001f26d8,0xf932c003e6219a0,0x3e4cf000f9a46598,0xcc47f000f984678424,0x1383165da]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 70 497 [0x7ec45b926d20fd049,0x83f257b6ad35d36d29,0xff00fc11a41fd08d,0x3fe5a10000ff96e0fe,0x80408048ca5080028,0xe52a4a1cbffe1cb6e5,0x10101000907fc4bff0,0x38395d84060707fc76,0x7080cb4d84000767]) (by decide+kernel)
def stopd6_47:=stops 56 [0xc419c6031655accc7f,0x1665800c5c43340062,0x599e0031748cb30003,0xfe021062ccf084800c,0x47cd2f8c0ecc9b59a8,0xf9e5f027c404dcfc0,0x9e6f0004f8809ba382,0x993609f8420de0020f,0x290be3009f846d982f,0x810734b6041cd2f860,0xd2f8d0734be0e6a22d,0xe684278007349e001c,0x5f2118227c1136caf0,0x42dc2220824a7a8dbc,0xc22d1ff00494b7092b,0x68be22d004f8494417,0x929ba0024a20de11,0x566e2f980012536e40,0x7a00fa24f801da9c37,0x1293e0884a5bca2129,0x7f59c8fa425084f802,0xa94013e1bd105f2cec,0x6f4dd001bd106f0,0x9eb3d1fcc000de9b72,0x949c2f40021db9]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 63 516 [0x14346c838720e9d787,0x30a28728d151d1530e,0x68d9b1290fa5eeaffd,0xa291b28ad11b5aae6d,0xaae95346d6aaab9b12,0x4e9850d09b3a8]) (by decide+kernel)
def stopd6_48:=stops 56 [0xe878c01c37425270b5,0xacfc7f2ac8fe2a5385,0xfe0a509496e129045b,0xe1292c5bad0c7f5a08,0x1e027c25288b75a28f,0xb152de27c25378970f,0x524f956c7f0f684a4b,0x2ac96e1ed094966002,0x5a496eb4709496e129,0x9492e1292ad96e129,0xe878cc1361e3104f00,0xf97d454a5d8a956965,0xe2f0b93e9822bd69a3,0x28f1099408a3c4a46,0x1af0bd940013c43650,0x4bca070f87812b2746,0xa000f0e2320203c388,0x1f919e1c3a633c387c,0x423822f0070dd78704,0x19e6003c388c807870,0x447d027940fa01e9e,0x501e21601e50369e5,0x8bc01436ca3c107d00,0x51e23200a3c108d0,0x119e163ae3027875c8]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 91 532 [0xe66cdba435e8a7747f,0x3d324c28d1a4c5374d,0x6e9bccd9b3a7453174,0x535b4ec44aaa88d952,0xb49b0ab4be8e8d20c9,0x84831b3646cd850d11,0x52d5a6c8d8d24d9524,0x924d8507cf2bfc2958,0x166e]) (by decide+kernel)
def stopd6_49:=stops 56 [0x2e903c846da078d0db,0x6a2089f04b4f2f9e72,0xfae0a72f42227d52f5,0x4f0404dcfc105792f8,0x9d11788279e0804c9f,0x8bc9f3022f26c45f10,0x19325c0064c9f0848,0x809ba3800415e4de0,0x41bc01e0804ca3401e,0xbee4f987908db7908,0x840a6b9f64213e0,0x40a8821ae0840a10d7,0x1ff00814b7102b42dc,0x2bf106f0afc417cb53,0xee5a13e6000afcdb00,0x48f53eda62f16aa3f0,0x93d490365a1ea4dd04,0xee97c009ba4fe0240d,0x4d4ee0020fba6f083,0x3d82166826a7b042c1,0xc5f909a93c10b09ade,0x3524d0f6041350469d,0xfe1352fb004d491ec1,0xfc004d4de2455d2f81,0x26a491a0048aba6f03,0x93242f820a98be3000,0x99263d]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 70 557 [0x72b6828868aa28d91b,0x90b09bba40c2d554ec,0xc745d494a3646ca928,0xa5dbff4bd1b0f1494c,0x14e2f57b7749d4a5d2,0x6f27179bebdbb7b8bc,0xb8dcdee373b0a6fae5,0x28fc5]) (by decide+kernel)
def stopd6_50:=stops 56 [0x1769820e5f024c90f6,0x8bb4c20be0c38ff393,0x13083780061c9f309,0x77004d48db300131b6,0x3c10b0498e6085824c,0x531dc98bf64f17e531,0x4c7b02046a63981023,0x31ec08d4d78f63408d,0xc6f05753223d82ba09,0x17c15d0098de0ae9a4,0x98bc0429b4c7b07d53,0x24c9a04849263e08f2,0x4c7b4a249af26928d1,0x43d8222089264d3f02,0x61cbec04931ec4933,0x9061cde07fa62f89,0x9264701fe0131bc,0x3ef8c3e8c0024991a9,0x261759f44674c5f26,0x985d66f024c2eb3da,0x24c3233b96ae98be0,0x3f08b7cbe049864673,0x8be4cb5b2e96b298ba,0xba989e200a62d88029,0x796c2989e4cb5f2796,0x1f98b7cbe5b1a62]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 61 570 [0x6fb9bd3a756dedfaa7,0xdd80c416e947dd22a7,0x710fe143f95c1e22db,0x1d00c447d28938fee1,0x3115c06200622b80c4,0x2c8d0188aedeecade0,0x2fff6f24e9c2b5765]) (by decide+kernel)
def stopd6_51:=stops 56 [0x1261f99cc0930fccee,0x3d96ca98be4c7e32f8,0xbe4c427086f024c427,0xb7cf65b3a62f8fca98,0xdf37932216f9ec0930,0x98ba00985be6f1a4c2,0x6b098be4cb6b2e96d2,0xd1f8026186f024c30f,0x2f8fce3f263f397cb6,0x8a627815298b64c0e3,0x6057a62f9302749e07,0x989e08aa627815e98b,0x498f64cb6f2f8472,0x12fa3262f90004c6f2,0xf6a898b6a898be4cb7,0xf6340931ec0930354,0x3043780024c6f024df,0x81263d81263699ec09,0x81ee98f6049b21ed6,0x24c0bf3d821e0931ec,0x498f604982827b0,0x1ac093043d80024c6b,0x14298ba5498ba04982,0x88d6e0989e045a6278,76]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 58 578 [0x722a2c8b6f6f1a2927,0x7a3aba50a256edbd3a,0xf37b7914b52caeb78d,0x78d148b4a2e6b54eed,0x8b9ff9d379444a4593,0x2b6f7]) (by decide+kernel)
def stopd6_52:=stops 56 [0x2e9322086b264410f6,0xe4cd0be4c14f2ea726,0x1872f8fd23f1a4c10d,0xa45d184c5d061c7e4c,0xc01304338026086f26,0x9e009830e6f1fa4013,0xa21b9200263700061c,0xc004c6d180098de009,0x5b0475317c01352368,0xc4c5f263f597c11d4c,0x2c4c10de4c7eb086f2,0xf20b705e9781654c5b,0xec16e0c12f6502dc61,0x1b60816e30f305bd82,0x3cc16e0e32ec002dc6,0xdb406816e69a0040b7,0xe5dc605b97680002dc,0x8fda3fd405b9675016,0x16e7a8016991e7ed1f,0x45b8205be43cc22208,0x16e5b82dda16e29d0,0xf60016e6f02dc417d8,0x16e6e8005b883781,0x16c013e60002dcdb90,0x4049be5f1]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 92 584 [0x6f22bade4add9e6f6f,0x404962b09446f569dd,0x4742520aeb7849804a,0xc6f56edbd5bff6f093,0x49e3784a4049c2b094,0xca5742501bcadeedd8,0x12a012a0974beddf5b,0x9b284ac1b773095436,0x65cffca1e6c25507f4,0x284b404b204b004ae3,0x802571ff9b09580950,0xf09682c612c86fbc25,0x29ba]) (by decide+kernel)
def stopd6_53:=stops 56 [0xf8d0404be080adccbe,0x84278004049e001012,0xbc0cb105f15847d080,0xcdd0fa8027c0032c41,0x39cc000659b7200032,0xa10b0fa95e15d08582,0x8fde5b842c22208924,0x47f12bc2178091ce4,0x2160be1ce10b0430e7,0x6e5f1fbc7f085ce2ec,0x6e5f0cdd6ea5f0cdc4,0xd411a579a2fe976686,0x9023525fc0811a7387,0x257e02408d39c22208,0x8d2fa5020469da08bd,0x9c3b56f208d2ed6ee0,0x34cf0408d187382046,0xd3b410234219e00102,0x408d0539da1110408,0x4bb046882fa70234bb,0x106f000468433cc023,0x69b72000234dd0008d,0xa10dd5808d2dcc0004,0x5c2e608d086b8c3c11,0x1ae48fe65bac046843,0x5f07d4d1235c2ba49a,0xc3742ba68e1ba485c6,0x57401]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 33 603 [0xd7d5d74a423ffa597d,0x3d634ac155c68a8aab,0x4df5c685d44c8dadf6,0x461]) (by decide+kernel)
def stopd6_54:=stops 56 [0xbd8fe7f31fc3ea70bd,0xbe0fa9a27c2bad09f5,0xfea5e8b8c7e0fa8b8c,0x2ff93c08bfe5f07d4,0x4d1223c9ea7f704578,0x4121247882090923e,0xd048491e21212488f1,0x121246c848495e3c4,0x8921a1212410d90,0x90dccb504486e67aca,0x449059400112494,0xeca9c48f9186922d65,0xecb59449a1ea488f65,0x44841f92b0123d4911,0x38625123e6503fcbd9,0x9940ff006eca004842,0x802412b374c4a00491,0x27a871c913a482564e,0x1ea4818378f5344818,0x70f51a4922f461a089,0x8e083f3012387a9268,0xe380246e83fce17a4,0x3fc01c37401238211c,0x56091ce60012388c8,0x2f9012686bc60448e7,0x6d51fc972]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 120 608 [0x254a666f7a1a26a1a1,0x24a3f924923fea98c9,0xd53425249094937f95,0x183879a01940e98ca4,0x5a6a4877a49074f14c,0x6f89692525a0e92487,0xe5742869da52ead078,0xca0701940eedd4a0,0x328744032842e80ca1,0x601947b7869d8ca540,0xe644c9244c4c191331,0x6bd64c6ca92c988df]) (by decide+kernel)
def stopd6_55:=stops 56 [0x2dc1126873ce0448f3,0x5042432dff642ded7e,0x22208922a0891b44f,0x539ea1110448222a0,0x7b120a0829cf507b92,0xec1f30448f30448272,0x123cc1fe08b7044841,0x2108b000448220e601,0x124541fe0011ae0011,0x12dcc0004491390001,0x8222a0858210d7042c,0x88b7c04821ae0861e4,0x28821ae49a0435c582,0xc127c61e4910445458,0x49a1ea60124d0f5342,0xc0e7a98170123d4c06,0x7f92f825a48b7c048,0x397c2211f844248be1,0xd2cfc242026e7e080c,0x437825a4841ec4840,0x2af83fcbe3fd8fe484,0x7c1fe109f07f861cbe,0xfa4f005848d7002c12,0x7f9378004b491ae016,0x8849e00221246f0010,0x26e8e001018737800,0x24206968e00242]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 83 584 [0x7a02670839072cbba1,0xfc2690827b02680282,0x404d407209ec09e82b,0x9f0209ec284d60504f,0x384fa14b7f84d80720,0xdede03281c27e00650,0x3f96c272026e2bbbbc,0x13f814001edbbfcde1,0x18856dede13d01290,0xf6f74280027b1d0948,0xec04de577779bdbde6,0xeff3b6f561c27f2d84,0x7ae]) (by decide+kernel)
def stopd6_56:=stops 56 [0x1fec9f0012d242116,0xc39bc55f07f80378,0x7fd226c1ff109d07f8,0xdb007fd27802dfc9f0,0x7cc005c09b645b3000,0x8426cc12109e582c12,0x30693e489c210d9305,0x5da90f600509c66d80,0xf681085cf35c18fe08,0x21ae1bf585b885da16,0xa5ba0680ad35c37eb0,0x97125b825c396e0970,0x44e5086b8227296e0,0x4e1ba47f084d91fc7b,0x8a30f3122d82ec0091,0x29436c0091461b6084,0xf5c58fe00ffe4f8012,0x810754219e0010754c,0xba003aa20de0ea882f,0xd98001d536c0075621,0xa3110070dd001d5a46,0xda32311684fa004e17,0x4904797a0e70479c1d,0x3c01c37411e7041f83,0xf388c800479c108e18,0xe80047d2388c980008,0x11e0a7374004ec11e6,0]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 36 641 [0x406209bc9be4313787,0xcb7f0a2a7af8bbf8d1,0x2929bf0c55ebc8a6db,0xe02c0159f9e34]) (by decide+kernel)
def stopd6_57:=stops 56 [0x210065f023c14e10dd,0x4200cde0478809b9f8,0xa5f000478809ba3800,0x8397c10d485f041421,0x421a5f4e08697610d0,0x1808697610d105f090,0x6000434db0010d106f,0xb2739c2f40043691b6,0x5f460c09768000604d,0x136c0060441bc18110,0x60177285a25e980018,0x16893e085a25b8b4,0xdc04007599e0eba05f,0xd82075829cf5a80eb2,0x1760eb105f03ac29e5,0x9f000eb086783ae9,0xb886e800758837971a,0xe91b660003acdb000e,0x8fe2c307584374003a,0x154822dc0139c9f5c7,0x4bd06b822bc00aa49f,0xc94bd1928c2f4f0c9,0xe454eb8bd192de2f4d,0x67803d0172172a72e3,0xa819c02c2e33c07a5c,0x17722f8020148f00b]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 25 649 [0xe30a1a21a0a28c4387,0x1a29bd630a8cb58e3c,0xd9b]) (by decide+kernel)
def stopd6_58:=stops 56 [0xde04b932f6a2e44b7,0x9b9f82100e5f2e11f,0x8086f2e1034b3f1708,0x100e6f0010b9537970,0x2d1c00b8404dd1c002,0xb8402150e00b840d,0x93e123884eae8420de,0x6001b60022e4f80274,0xe846d9800b9736cbea,0x650e2cbd5cc84274c2,0x812286ca06b823b,0xac1224e8c341225eca,0x93bf9816ac01ea5c84,0x8a246786e25db008f,0x53942ecf7e2879ca3c,0x40f53ce5003c510b1,0x1e07a9b7e81ea5d9e,0xe5003c0907153822dc,0x3df8486799e0411f35,0xf467803df8d7f5f8b7,0x3890cbbf411f27e500,0x19e6dd1fc00a9c9f15,0xf52ec69b909f94032,0x27ec047c9ffd60b7b0,0xa8c3cc12024b700243,0xf5186d8207]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 38 654 [0xfcc1c9d93bb723fcb3,0x510515105087b728dd,0x474145490a20a49150,0x2521443]) (by decide+kernel)
def stopd6_59:=stops 56 [0xd3410c35e500043107,0xc61a30b7043023e6b8,0x14efe18798c4411f35,0x7123d7363f80fc30d7,0x9099629dfc50f3003,0xb9d1ec2420b12e4002,0xd848477a5c8485a176,0x885c84844175802425,0xc43640048441b4121,0x51219e67c3004d8009,0x2798007a890cdb040f,0x1ea61136c103d4c2,0xbb5cf8f60b107a972,0xdd47bc00f52ec1ead,0x45d83d621720f5105d,0x6ea4dae8401360f58,0x7ac4364003d441b40,0xac236c212001ea6d80,0x2065a1a08ac25e8007,0x9b689f9402d19f2800,0x5021077000437333c6,0xcf312811d7281443b6,0x6ca0008421c001047c,0x989400121728002888,0x99400120f28002a485,0x825667ca000a120e10,0x3f02c4b5000]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 66 547 [0x9098cbfd2149845369,0x37ffe90994484c8253,0xaf4dff870a58369369,0x38536070a68366c3bb,0xc23bfc29c029b029a0,0x40a74484ce04cc2429,0x29e12135014e8909a,0x24a94854004d82429f,0x136814f8948540053c,0x5fe]) (by decide+kernel)
def stopd6_60:=stops 56 [0x7ff052cb7058847c9d,0xc52f7f202cbe0029d2,0xd677e2ed01bf8bbfc2,0xfcd0b79df8b3fc2c52,0xfd10bdfc20befd80b7,0xfc20defd08b731f8bb,0x66007e36c07e886e80,0x727cc26009f01fa91b,0xa11ae10901f8d70037,0x1219e629dfcc0f501f,0x19ae0053bf8d714efe,0xbf8b3fc80b2d807e12,0xe2cff442d7f082d901,0xbf0ddcb7309fe2dcc7,0x8d301fa21aa03f0835,0x7e35c07ea4699801f,0xe8c7b01f86ee6b984c,0x4fb408f93f3823e4da,0xf2fa509f441f98023e,0x811f2744047c9e1080,0x1c8411f27cc047c9b8,0x4203cde94004fa21,0x274256209e950841bc,0x189508db095c4]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 56 673 [0x4e951077483903ff87,0x83bb0e1dd870f74143,0x683bb24850d1b20e1c,0x76d555b497a7621fbe,0xa1cb35dee18dbd070a,0xea4ad453]) (by decide+kernel)
def stopd6_61:=stops 56 [0xc9fa412b26cc04ac9b,0xa526e104ac9f08484a,0x111ec25637526c256b,0xc130a97c81108f9368,0xe70609b64290609760,0xb839c1823bb36c8520,0x825d985ef16e68c2e5,0x523f85ec1825eae9c1,0x60a42f81821052f97,0xe5f2eac7f060836cbe,0xd68ff381825d830420,0xde300c12ec18220be5,0x6cc000609b60018220,0xb3c0829a7980060d23,0x5f0040993e00f0534d,0xde07d800a69bc14d10,0x6e4000a69ba0029a20,0xf8a4c36e5b980014d3,0x98a4c36e6b824cc2a4,0x3d470f50498d249f04,0x6dc10e5ba054e17a29,0x21cdd04986dc10e6b8,0xb60871dd9760cf0738,0x40b9c2f41ce0871dd9,0xf8030c93fa810e70f5,0x364f986e0176619084,0x1e01e608708196e00c,0xf02]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 26 666 [0xbefaffc3bae90fe1dd,0xd0e53fc05c3d3ffdf4,0x1549efaeba1e]) (by decide+kernel)
def stopd6_62:=stops 56 [0x8708296e00f021cd7,0x7043d02f80021c61ae,0xe0010f00cf043838cb,0xbaf2eea021cb740c8f,0x3882f810e14f2ec10e,0xf043c22dc10f48bb04,0x7d800439bc0010e10c,0x439ba0010e20de0,0x10e6d80043c43764,0xec4013e0010f48db30,0x43c235c2120010e6ba,0xaecc213eb010e5b800,0xb9821c21aebb5084f,0x93214936b010e10d7,0x9340d93a0e70db93e,0x24f51c354127a8e1ba,0x4d86dd116e1b7045b8,0x3c04f824da13e0939c,0xf1938f63270db97609,0x609b04988278006dc9,0x33c08d7049c227c126,0xe093b04f824fd13e09,0x9f049a427c1260861a,0x824c36e08d7049aedc,0x260db27c1260903a6b,0xdba235c126bb927c1,0x1263270db9b6093]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 30 681 [0xdf4286873746aff0a1,0xa14c29374adcdf4d75,0x1ae91a14ecd1]) (by decide+kernel)
def stopd6_63:=stops 56 [0xe7d470dd0498c9c9b,0x39c10c35c1cfa8e1aa,0x7a839d213e0e7a04f0,0x7a151bc70f53415138,0x8e1f261dcc5ea07ce1,0x5ce17a0062670dd9d9,0x52759c2f7502387a84,0xe1ba119385eea4470f,0xea387aea3810dd01a8,0x5ce1eba902e70f540a,0xa386aea08c9c3d7504,0x4670219ba8e0435406,0x2f670dd1c39c2f42,0x35ce043342f67021ba,0x803d00e21600c3a4f8,0x19c02c1c33c07a3867,0xa2064b739c8be0140e,0x13ebbb1fc61a0cb2f6,0x23e1bc821004f8d242,0x3b4e083f1046109f38,0x438e209e13e9c107e1,0x727cc071c9b0e3c427,0x58c9f0e3c227c2121c,0x9c108e0010bbd37801,0x870013e9c108e00276,0x211c106f00382010a]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 56 688 [0x71f46c6c0652dca8d2,0xcebb740652dcb27659,0xbc6de8a61a28f3073e,0xa368e3eee66c8ce491,0x24a21af80c3df019d8,0xcee68ff154cac8ff2a,34]) (by decide+kernel)
def stopd6_64:=stops 56 [0x2ece1ba0085670dd,0x27f386e8005d9c354,0x3000e232bbf3000db0,0xe1b66001c140a324ef,0x4ac9f0958a7c9d3108,0xba8426d604ac9f0b98,0xe7021ba2a93810dd1,0x382a25d8a1ce043545,0x17d802a25b8545a16f,0x301512ed04a3f85444,0xda094013e002a220de,0x48f302f4bc30002a26,0x1c01ecc510b3c0b314,0x6780f598cf00781664,0x8cf000b30c41c066c8,0x434002a7319e0f1059,0xdc02d6633c002cc0a7,0x467980598eb059841,0x4434002cc210e06b80,0x42cc0005990b000b34,0x8480059907000b352,0x6015663ac002cd0907,0xc75e62c20ee00ab319,0x1087032406633cc662,0x25f180198b21603316,0xf137b30809b9f8209e,0x6f00cc2026e8e00104,0x334210]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 48 701 [0x248a41ed9a201942b7,0x275d295b94637544cf,0xffc3bb75d8d1b0acdd,0x6f9850d0dfe9983941,0x3a3ec818286828a3]) (by decide+kernel)
def stopd6_65:=stops 56 [0x8fc41f485f18cd08db,0x833c17a5e2f0c7b5e0,0xbdd4c0b506782607a,0xca4b73c1172dc246c,0xdcf0464b7413822dcf,0xaf5e38febc51ffd6a2,0x87cb7f442d2bc247e8,0x60b75e58febc91fcf1,0xfb042d2bc24760afd5,0x18a93e0862a5ba0a47,0xb845c616e090565b80,0x325b93ac616e306525,0x7868c9f01a861ae302,0x96e82d1fcc3e30b706,0xd482d2dd05e3fea054,0xcb5d413b2f7520bcb7,0x97a0cf0013b377504e,0x286dea06896e12309d,0xbcf2dd79ba8b700313,0x5077e6b80d450d7d4,0x81029cf508b829cbd0,0xbba814e5aea05397ba,0x91829cbd067800539,0x1065cbe]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 34 708 [0x592059037858e3a52,0x61640e85960594058e,0x405940592059805944,0xba1668e85980596059,0x1616711c6167016719,0x3a1678e859e]) (by decide+kernel)
def stopd6_66:=stops 56 [0xf822e1972f810464af,0xc213e11708c95e1971,0x8ca4213e006524f845,0x9c85fa811ce1ed045b,0x35c06a046bea041193,0x433c19e0a21bba8104,0xea5459ea545d848c10,0xd750464b1ce1192c57,0x9f09182c4bdd40b12,0x88219fa910435c9d61,0xf000f693e2a11fc246,0x97642f08b95fa832e5,0x325e84649e657ea418,0x64213e002324f82c42,0xb42325b87b422e5b84,0x7b751ae2a1d45b87,0x708b8c54b7d48292dc,0xc0350c54d718a8464b,0x75065cb6d41170cb9e,0x1708c9cfa822e0a73d,0x2e6b90bf5045ce7d41,0x8967a822e10d701a82,0x93d7504649e673ea41,0x5c06a08c9afa816211,0x2461170867ea08c843,0x30cb97c1234198433c,0xced217c12]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 53 657 [0xdbfc2cf02d002d008b,0x901689ffeec7e30f75,0x943a16981698169016,0x6a816a8e85a8059805,0x85b005ae1616b0ec61,0x5ae1616d016c815885,0x6d17f859e05b205b60,0xae85b83a16d9187ba1,0x16e0145b]) (by decide+kernel)
def stopd6_67:=stops 56 [0x83527d7a63faf447f,0xb8fe387084faf547f0,0xf1c58427c00e2c9f5e,0x5b87a4f0239c120dca,0x7b23f87a7d15e7873a,0xe39d185b87a410c39d,0x89e257af747f5ed8f,0x35e2043341ae0a21da,0xc1afe8af06b9e04738,0x6b820867835c10c39,0x814e76835c22208ed,0x74410cf06baa2ac1ae,0x27d7c23f825ef97c0d,0x109f1c3829cbd31084,0x9ea5b820eb8c3cd072,0xe10db041d727a9e608,0x886210db5f18f6083a,0xf6089ee10d75f28f60,0xe090765bafa47f5f38,0x1ab485f2fb47b5f58f,0x1bc00c464ff00d593e,0x6d800d5c4374006ac4,0x109f01909f3000356,0x2186bda0430f3b]
set_option maxHeartbeats 0 in
theorem stopl6_67:stopL6 stopd6_67:=stopg6 (stoph 7 147 [0x16e71db18787]) (by decide+kernel)
def stopd6_68:=stops 56 [0x9933d7de3f821810d7,0x20be04199086780041,0x41bc0fb00199378332,0x26dc80019937400664,0xf11f8782d09f300033,0x408436c05a0409b6b,0x8804c9f420c465f5a,0x804ca34004188cde04,0x679840c9125e800408,0x1e6020040cdb050020,0x79800819436c1040ca,0x32ce3040cbb4008206,0x770f3059840cbba810,0x33cc1040d21ec0820,0x35c1040f21e6082861,0xba04103086b8004103,0x2f4ba05e942ea002f4,0x8102f4b605edc2e900,0x3cc17a109e000bd27,0x8cc0bb406981a68013,0xa84441303d490a08b7,0xb4bc60d0b704c03ca7,0xa1f1002dac0f811185,0x87c200b6b03e02dac0,0x1e8082dac0f40b6b0b,0x6e000b6b0370d05b58,0x81802f4f90b6b008]
set_option maxHeartbeats 0 in
theorem stopl6_68:stopL6 stopd6_68:=stopg6 (stoph 69 733 [0xa29f3b3d29b67cecf,0x53a0104f63434290a2,0x72a38c45293791ae9a,0xd8d7a746c9d22a2b7a,0xeab8f19638a414549c,0xb4edb29d1146d9157a,0x15b2b654]) (by decide+kernel)
def stopd6_69:=stops 56 [0xd3005e9eac017b70f9,0x5060bd2f03de0bd2f0,0xbd287c40600bd3e0,0x2f6e1f081802f4f86,0xc017a7a02600bd3d18,0x2f421b801802f4dc34,0x83d2e45062232f580,0x460981ca80446c0f96,0xc17e64e888cd303d44,0x2601ef3950300f79f2,0x836170d934c03de7a8,0xcd303545060981ea2,0x886b5817245d605e8a,0x81b26a0303c4140607,0xa9605ac06010d90101,0x72273605cb004e93a0,0x143c41302878b005a9,0x2810d900c0a1b2698,0x6a80d30355002607ab,0x30345002607885a581,0x804365005a581e280d,0x7882cd817319817281,0x191eac025c364130b8,0x282607a826090f504c,0x4130c87ada04c0f524,0x4c017e7a843c1303d]
set_option maxHeartbeats 0 in
theorem stopl6_69:stopL6 stopd6_69:=stopg6 (stoph 186 750 [0xcde2e8ce9c52f49d6f,0x968d74df4a3fba5256,0xd1462b7ad7a52749bc,0x90d0fed4eb7b795253,0x15224db38c8aadd2b7,0x750ed1056651938d15,0x58ad595b451aea2951,0x924e8d39629750ba4d,0xd24a4359a47f248d14,0xf9eac68a59e4ea4b98,0xd252e6acb9e4e85679,0x994e2cc89926a4b31f,0xb3a57a214975116543,0xb14654f997e32c8592,0x9d22fd54d3ecd12448,0xd1d353d7a93cca985a,0x28ace714b3d9ce2850,0x2e926195b339d6c8]) (by decide+kernel)
def stopd6_70:=stops 56 [0x354130087a8004c0d5,0x4c021aac1a16a09804,0xb508eb02d580f0cb93,0x5a9b2c020d3cd958c0,0x14a1bab18043558040,0xe346986b4f023cc00f,0x4040c01e0501130d69,0x43ccf0280111300781,0xa935cf0204e9ae7a03,0x9d27db00f467803c0,0x7980f450cf01689ff4,0xe1ecf0d44b31399e04,0x8d02d4d33c0816a79e,0x1140889803c08a2267,0xcf1468799e2cc96678,0x4d0021fa9e680f3435,0xe043953cd01e040bf4,0x1e0411133c08c4a799,0x38c7811c718f023cd0,0xd34078ace69a03cd0d,0xe895680c4e5dc63c68,0x4024f26d01e5869c60,0x3ce31e0865c63c10db,0xb33d501be799ea81f7,0xe599ea840b3ccf037c,0x3d5021a67844]
set_option maxHeartbeats 0 in
theorem stopl6_70:stopL6 stopd6_70:=stopg6 (stoph 150 774 [0x386301430d03080a45,0x775196ce18d018c8af,0xa1880185818504b491,0x18b050c4c77386123,0xb9e18d802c018a818a,0x53a93ace18d8e86303,0x6a9b46b554c90c7049,0x3d25c3cb96d4863805,0x4e7e792431d33c31d3,0x967900b05b9e901602,0xc840c8020c7c0c784,0x490646106442431d13,0x63c12a64b060c8caf,0x812a60160480e00640,0x249b20c984864a064,0x38049aff7d0c940c9,0x65206506619101938,0x89af4864610650064e,0xadcccf67b664da4194,0x1c06ac5d25c32a136a,0x1c00ca80]) (by decide+kernel)
def stopd6_71:=stops 56 [0x99e047982ccf037cf3,0x1667816a6d8f847b05,0x599e086582ccf0436c,0x412e226781037cf30,0xf020989ea627b85d9e,0x6097ea5b9e040c73d4,0x9e041013d8f021789e,0xccf022459e6097ee5b,0x1e6085aa599e046293,0xc01e0414344d07e781,0x95643ccf020a18444,0x159e04799e05632246,0x3c0b22260b20fd4f33,0x25fc96e78164088980,0xca8208b73c08c5a798,0x2624f045b9e043c33c,0x10405aa26781041a7a,0x84873cc49e0821ae78,0x11c4bd3cd0556799e6,0x3d08f4cff44892f7d,0xf001b127c07a0d899e,0xbcbdf46e52f8362109,0x597603d18bccf31898,0x8ccbd00631f467fa24,0x1a99e03d18cccf31a9,0xeb219e02d7a33c07a3,0x69fa5810d7f4b0b701,0x3c31708]
set_option maxHeartbeats 0 in
theorem stopl6_71:stopL6 stopd6_71:=stopg6 (stoph 86 811 [0xa2a5b0eb48b9473d25,0xb73c68bb679e147452,0x363c292cc52851d26d,0xa2b4782b3c6852b7f,0x63a6796b9e4808217,0x31152b51441831d09b,0xb630d9e3414718b3c8,0x685c2ecf34c02c0949,0xd1a28782924356c428,0xe07d07a6]) (by decide+kernel)
def stopd6_72:=stops 56 [0x93679602d4d3dc109b,0x1ec010cca1b624f05a,0xcca1365cb19f93e575,0x4a20861ce510824d91,0x67c2fe4f820aa8c39c,0xc33e0861ae19fb04f8,0xce0846a30d713a8c27,0x20482ac9f0bf820559,0xf86bc613e0ac02ace7,0xa6b8231b96e010864,0x21ae0820a10d700082,0xa30f6b01cd2f820a88,0xc39c0073461bc0839,0x609f044db1873a1141,0xf184f908c10c35c847,0xabfb1f41211c61ae36,0xac0494e7044f90929e,0x31c82187388b4613e0,0x118ec61ce6390030cf,0xe00c7a478031d8c33c,0xc177803525b86a5a16,0x4fa1247f016861b76a,0x4d390bd4248de409c8,0x4f80b590db0027727c,0x4fc8c85ee4105f70c8,0x23100]
set_option maxHeartbeats 0 in
theorem stopl6_72:stopL6 stopd6_72:=stopg6 (stoph 37 819 [0xe619dca01c001602cf,0x3680b01555d6602c19,0xeafbbdafb8adaf6795,0x760676067406742641,0x3983ffa4e0e0ce8486,0x33c1]) (by decide+kernel)
def stopd6_73:=stops 56 [0xd019041bc0fb0190de,0x436c064886ec80190d,0xaff47f019291b66006,0xf82181107044fb1873,0xc31f9ae4090430d70b,0x8c27c2ff6810c48c10,0xaec2a2ec113ecaf5ff,0xa861b60950c3cec2a2,0x3f6c13e0015230d700,0x4b0430d727e82186b9,0x1818939c1581639ce8,0x60684f504269187a82,0x58189182b030220e08,0xa43125ea136c13f681,0x343124f86843125e89,0x831257b0043124fa1,0x13e003124f8624b15e,0x9e5d89a43425e86242,0x60f5134d84279f3610,0x9f134d8086e89a5807,0xba851b01a13750a360,0x49d041a12f6c068421,0x2749f0d0842740068,0xb0560219e0ac1639ec,0x219e08bb04fda0560e,0xd82c67d85458ebb058,69]
set_option maxHeartbeats 0 in
theorem stopl6_73:stopL6 stopd6_73:=stopg6 (stoph 38 828 [0xa93549cd355ac69cf2,0x725d4ba9b0f932ff26,0x13ae9d490d2535d32f,0xcd39dd669b]) (by decide+kernel)
def stopd6_74:=stops 56 [0x1ae173b010d75960b7,0x10c3cc40f389b59602,0xe48d27d0a60861cf38,0xd80a2f822468c39c40,0xd7188552dc4624ff27,0xfc4626861ae20718d0,0xc40ed09f6038fe8551,0x12ec40e609b1189a27,0xa6b83c410c35c86a23,0x186ba018d0d7043013,0xc6873f00430d704582,0xaf485bda0578c3cc10,0x638c3d4104c461ea0,0x20230f6041dd187982,0x2b8c3cc1140461e608,0xee30f3043531879824,0x10c44ed0c0a09e7681,0x8c3ced021811130168,0x1d130436b18798216a,0x43028e11130008605,0xa82181393d8109acb7,0x60860a54f521b82187,0xf07b8c35c3e60861e,0x485918798218c96e1,0x1ea086083d834608b7,0x21879821910f590086,0x860441cc0]
set_option maxHeartbeats 0 in
theorem stopl6_74:stopL6 stopd6_74:=stopg6 (stoph 30 830 [0xcc82868a923442ffdd,0x25d296a01100a4a20a,0x20c744a49311266039,10]) (by decide+kernel)
def stopd6_75:=stops 56 [0x21359ae1a30008d7,0x86084581f60010c458,0x644456400043115000,0x5244cc000431130008,0x38435c10f1cb700086,0x810d704319086b821e,0xaa0719764bf185be01,0x1ae31a0435f82a186d,0x3f8c6510435c78e882,0x25a30b70d18427d0b6,0xc3040264fa104a92f8,0x3e3040437825a3041e,0x49f0011d186b803209,0x5830d70031927c6084,0x10b64f83ec3464f00,0x937203464ec80d193e,0xa4de0012d186b980d1,0x2c0060804ca3400412,0xe8028193e0025a3042,0x6e8005d8c35e40c886,0x900017631159000a06,0xb9654213e006aa30db,0x1fd60f1c9f0b28c086,0xf000a819f41217cc09,0x9e813e247a05f21747,0xaa817609ba05f05]
set_option maxHeartbeats 0 in
theorem stopl6_75:stopL6 stopd6_75:=stopg6 (stoph 47 837 [0x525588292347492a21,0x30ace7ad100c600b02,0x8ea68e4da7c9569f27,0x35753bdd49e93a4f78,0xf24a93fe24a4920319,0x9319]) (by decide+kernel)
def stopd6_76:=stops 56 [0xa05f00a058cfe1409f,0x14ba05d82c6817a0db,0x10dd014041bc03913e,0x1cf3e8c00a06d80a1,0x55a05f5013397c097a,0x27409e249d00e79bc1,0x1cf447b02a01cf3d89,0x2ae817c028073cdea0,0x68028cfc05410be7b1,0xd00519f4179a05e05e,0xa00a33b851340be079,0x8028cdea00a32c7702,0x8002a06f500d897c02,0x4be054021bc0015033,0x302cbe0b3d027a8217,0x1633b8502795502ea8,0xb1a05e500c497c028,0x2ea822086f052e8174,0x2f30502fa8342fa750,0xe2b480278c502ea844,0xa06e00e44f00a1c8d,0x300281b40284437240,0x209e99a00104f4dd,0x59c27a4e8209e84374,0x13d545c8]
set_option maxHeartbeats 0 in
theorem stopl6_76:stopL6 stopd6_76:=stopg6 (stoph 70 845 [0xb7c46c29299038a492,0x295291a494b5d2df14,0x49526d254a392356ab,0xa4d85149254a428a52,0x2526d26d26d246d254,0x498d21d36a6ffb4d85,0]) (by decide+kernel)
def stopd6_77:=stops 56 [0xe8009e96337804f49d,0x7a5c84f510437581a3,0x8027a5e84f5a17b382,0x8fa6027a5c84f44179,0x9e9b20027a20dc2b5,0x17290bd0056b274c00,0x40b9086e80040b9374,0x5502e4b90b382e49d0,0xdd06d82e4bde00b927,0x85ece05c9720b94410,0xb9105e6005c97a0b96,0x3a45f004e9805c9720,0x741f6001726e000ab9,0x9000b9106e0005c883,0x5f0243096e60002e4d,0x19e7681c65db03c1c6,0x86b80040e335ed0207,0x16e0e34410d7040e30,0xd8d1b7801c65b838da,0x3a18cbb0d6b427c35a,0x3b04cbb0f3b044bb0f,0xd079cbb0f3b054bb0f,0x2edb2194bb0f3de2ec,0x14042db219cbb8025f,0x48692ee00d4cbb0168,0xb500dbb]
set_option maxHeartbeats 0 in
theorem stopl6_77:stopL6 stopd6_77:=stopg6 (stoph 54 853 [0xe97694872953195a5,0x74e4851b490749b765,0x6e4a4529364ffd26a6,0xcefc346ca8933af267,0x91a7fe56a5fb13ff4]) (by decide+kernel)
def stopd6_78:=stops 56 [0x1f402a8065da8010db,0xec02ec2970021b6c17,0x17c86b1f8a0b00bb1b,0x86d1f600804c9f4239,0x1bc010d64f0060c93c,0x9d0100402651a00239,0x564db0086d2740306c,0xc2b25dc60ac9768000,0xb290be00159b86d82c,0x6f0564417cc1d1fc2,0x1b66000564db001591,0x5da00017536c005669,0x5106f05d4417d182ea,0x2f97660005d4db0017,0x6d036686db6e45f141,0x66db68c68db4025f2,0x6846db68df0db40d84,0xa00ff93681b2c36d03,0x1f481b723e9b460865,0x31f2da3723e9b190e3,0xa4db68c1573e5b10e6,0x9d26db02cc21966013,0x1b60f1054dc36d0de0,0x27c1e2909f1ab8276e,0x1b9045bb07c7f4809d,0]
set_option maxHeartbeats 0 in
theorem stopl6_78:stopL6 stopd6_78:=stopg6 (stoph 52 845 [0x1a9850d542a43520ad,0xa1ab91e9b61af01ae8,0xeda93690d68af6d26c,0x3600d1f86be2529a52,0xb081f6d7a4360035f0,0xa1b101b081b1094ba1,0x18e99e1e9b]) (by decide+kernel)
def stopd6_79:=stops 56 [0xc410274d761082749f,0x9d2743720813a6ba1,0x182749f0dca22dc162,0x1525b86e510274d761,0x9f0dc82a413a6b86e4,0x220be3228427c01914,0xc15308b7900a92f415,0xf6001526f000548433,0x1526e80054883781,0x549b60015310dd90,0x25004f80054d236cc0,0x5308d7084800549aec,0xc27084fac05496e001,0x2e60a9086bb0a4213e,0x6e46ae5bac0548435c,0xd5c13a6b897c13a4f8,0xc09d26db0984bb0dc8,0x5976c2b1fda02749f9,0x3004f897c213e25f15,0xdb12ccbb6c23e1bc87,0xd2790ea109fc009d27,0x409d27e202749d1009,0x10085438006e49f8,0xb42106f0010c2d379b,0x36c6b3109d1ac88279,0x6b24f981ac936d8c42,0x1086b24f8424]
set_option maxHeartbeats 0 in
theorem stopl6_79:stopL6 stopd6_79:=stopg6 (stoph 34 867 [0xf428687df5375375d2,0x8513b7a4d38af53f73,0x8ebbc9d9d12b369e7]) (by decide+kernel)
def stopd6_80:=stops 56 [0x4db6178426c015b49f,0x13e1ff05a936d9602d,0xdc93e603fe4d87fd6,0xe413a6dee0dc9760f1,0x49690bedc09d26f706,0x92c1b65f000424b33c,0xc0092c41bc00c8e4f8,0x7d1856659980024b36,0x6a0af06d96e0af43b9,0x85bce0579660af0589,0xc5ee6b82bf016e0af6,0x882d815e8772d8002b,0x300af2cc15f10b5057,0xaf106b83ec002bcd6,0x579aa0015e20d600,0x15e6980057c435640,0x8ab427c22b389b300,0x9d08a8827822b809f,0x2a909f08a9826c22b1,0x2a0b127422a0db27c2,0xf3828cbb11ca427c2,0xec3ce43b2ec3cf90bb,0x4bb288632ec3ce5072,0x30ccbb288692eca30c,0xbca0254fa61a942eca,0x2ab04a976649285d95,0]
set_option maxHeartbeats 0 in
theorem stopl6_80:stopL6 stopd6_80:=stopg6 (stoph 29 872 [0x9e9ced480b05b92cf2,0x69366cdffd29b567a7,0x4f6ad4c289297]) (by decide+kernel)
def stopd6_81:=stops 56 [0x6d019249b2848254bb,0xe0064b0467a0680953,0x27c3fe0fb2784191cb,0xfc82743fe209e0ff88,0x106473783ff109d0f,0x8021e49f00333286e8,0xde09f882f827e1072f,0x6e40009f9ba0027e20,0xa727d86e3e980013f3,0x7cc391fc94e109f004,0xcdd0013b106f04ec41,0x36cc0009d9b720004e,0xf650dd61d8ee02d14,0x450b2dc0052ca1b601,0xf32858427c0142c9f0,0x25e8344417d6810344,0xd137800344219f201a,0x3740034441bc0fb000,0x89b6c3d004fc8000d1,0xfc5f1399826cc0006,0x27ca1a3512ed8823fb,0x917c002ee50db00351,0xe0055e4f8abc116e53,0xa1bb0816a4fb405a93,0x32693ec431fc00f24,0]
set_option maxHeartbeats 0 in
theorem stopl6_81:stopL6 stopd6_81:=stopg6 (stoph 37 862 [0x4a634f7bb4a47e6d32,0xe7e63cfb6d486d626d,0x29e7e7a7a79f6e7db1,0xb0273c31d1]) (by decide+kernel)
def stopd6_82:=stops 56 [0x9f42095a5f1411f0de,0x6f14100993e8a0821e,0x37c9f300b326ca0808,0x95a6f001078d37800,0x651a0050410f51a002,0x50402150e0050402,0x70042b286d948420de,0x40142879ae0017650d,0x9000dd66ec8004e937,0x856511990006365119,0xd15900017651159000,0x60079650db9000a143,0xa6006aa50db305211b,0xf2c0bb9436c00b5ca1,0x1fc10ad421ae3ad485,0x6c79ad09f6238fec45,0x1d76872a5da0b40f73,0x6b45da00168db8d681,0xaf1811639d0025479c,0xee4fa004d0cf400a11,0xbf27d02c046ba1f41,0x92a5f46040bf33ca22,0xe0895e5b8262497a08,0x395084f92547e24a8f,0xa52dca22109f6258fe,0x2e45f460410cf401]
set_option maxHeartbeats 0 in
theorem stopl6_82:stopL6 stopd6_82:=stopg6 (stoph 56 384 [0x81c36c33d21b6052cf,0x7671f67997c1b701b6,0x806d6009c1b2bf89be,0x781b89186e006de03f,0x669cca59f6da1b881b,0x30dd0486e606e406e4,0xcc3760375037403753,0x1ba81bb81bb890c80,0xde00dcc48646661bc]) (by decide+kernel)
def stopd6_83:=stops 56 [0x722b81722bc1055cbd,0x7d003249f0487f2bc1,0x545da0e0a8db440842,0xa8db8ca8b1d6397,0x72e4fc65455c6545da,0x3c09f045c62c67822c,0x678e5c213ec4d1fc59,0xb917d18b0433d0342c,0xc213e5b915c5b915e5,0x1beb436d02c446ba20,0xa313c9f4064f686da0,0x53f27e33423e33427d,0xf09e35c89e35c89f40,0x1b600bb64fb1447fe5,0x109f003fb27e705a42,0xc37793e8372c36c7f6,0x2086f465847c6584fa,0xc60ab8437790427a37,0x9f311821b6157084e,0x5c219b1b90433895e1,0x204c9f46230432e305,0xabf22f4c861572f107,0x15cc7f31c8bb0]
set_option maxHeartbeats 0 in
theorem stopl6_83:stopL6 stopd6_83:=stopg6 (stoph 99 282 [0x77022b037a121bc892,0x6e465ffa4376037302,0x3ec61be09b437b1398,0x8cd21be99fa9cc3721,0x121bf01b9890df00df,0x7d0373037b0380037f,0xbe1c1090e047422c03,0x2435f0324038300703,0x432603250db4648702,0xffa43830d870a07082,0x800700386038703861,0x90e1c486ea24327038,0x401c581b081c501c48,0x974389037e0378121c,0xfa94ba90e304ba1c50,0x4b364]) (by decide+kernel)
def stopd6_84:=stops 56 [0x1bd1b90264fae9c89f,0xc8bc21cf22f06571b9,0xee46cf2f8c722e82af,0x64be15bf22f98a7c8b,0xae7c8bee45712fb902,0xe4b9e9c89e195f2278,0xf31547f301572e4c10,0xb1647f62b8fe271485,0x12f44e20db2f98b63f,0x228996e8851fc16227,0x38ff6aa1775110e5f0,0xb06f8427ed037cbb2a,0x227084f95247fa8a8b,0x50b3b55011e751216e,0xea02086b80a808d7b5,0xa2cea026cb7a82472d,0xea02c4b5a80db2dea2,0xfb9e662a1375110435,0x8f35ea1d24b7a80970,0x96e0df0fb96f503ee2,0x2dc0540fb9ae1f7113,0x1cb606f944cb7442d4,0xa037cf3a85472dea22,0x16a]
set_option maxHeartbeats 0 in
theorem stopl6_84:stopL6 stopd6_84:=stopg6 (stoph 71 909 [0x5ac6c68a92936911a2,0xc924ac5c95a49b0a6a,0x4a4d89062cc922c92e,0x5d980e06862eeba69b,0xd57d687e79905107d5,0xb76ed0a4a8637d95d4,0xb32bb9f98dba67a9ae,0x17ab3]) (by decide+kernel)
def stopd6_85:=stops 56 [0xa037c21ae02a037cd7,0x2dea317cb7a8c5d2de,0x38435ea3184b5a8549,0x1fd8c63f98a849d411,0x7c16a4f82ced176c65,0xc671fc1660df086783,0x9a224219e0b30a5976,0x688219e0b30410cf05,0x4f8017d93ec691fc16,0xb570db6358fe2fb08,0x7f2588427cc02b86d8,0x244595e347485f31b4,0x5d8232896fb8ca25d8,0x535c12a06a9e6a8a2a,0x6a9b6a911a5dac040d,0x127682098a43f372c0,0x90bdb41312f4104c41,0x1086e8004131374263,0xe5e82044831ced0413,0xe6e831c2825e83dc18,0x9760818e10dd000818,0xf040890419ce1dd0a1,0x27d9082cbd1b183dc9,0x5323cc742c89f17eb2,0x61f3645db214a97a09,0x3219c97]
set_option maxHeartbeats 0 in
theorem stopl6_85:stopL6 stopd6_85:=stopg6 (stoph 51 915 [0x5354767a5b30e5ccf2,0xeed847921cb0038057,0xee79db3d0c9cc3970b,0x3a12760acf7733679e,0xd19d47751fd46f6786,0x3fbd6329685ea238be,0x7ff4]) (by decide+kernel)
def stopd6_86:=stops 56 [0xcbb641a52dc131bcb7,0x1e60813690f6178851,0x2f884214127c106d52,0x9a42f841690bd261a4,0xf17ea427c6d690be1a,0x217c095243cc742909,0xe0a1485daa485d826d,0x5485ef0484f822d213,0xc339485d87cd217629,0x796e4d5485f194d217,0xa90b704247487b0244,0xd8e6909f638a42dc34,0x9f178a244bb63aa427,0x42f4b3e2ef2ec00bc4,0x6a42ec36a90bb35da,0x9f146a427c41e909f1,0xbd2f5935c9f210a24c,0x1ecbb63ca42ed231dc,0xbb9c90bb481072f923,0xd2442f52082f829e90,0x120433d2522ecc242e,0x74024106f0014893e0,0x90db009221bb200243,0x24a46d9800]
set_option maxHeartbeats 0 in
theorem stopl6_86:stopL6 stopd6_86:=stopg6 (stoph 16 237 [0x29903cc03126532d63,0x39908398039801833,0x399]) (by decide+kernel)
def stopd6_87:=stops 56 [0x9f3788427c79e90be,0xfa3fa4080853785e61,0x44a8234ee1ada42f98,0x1013b8103ac2027b02,0x82220cb0809f80811a,0x11919dc082024df3d,0x8504be07b8404be041,0x421bc0010404de080,0xeb39c2225012f4104,0xc2220cb0469da0811a,0xbd0432d2f512e0f727,0x1966e8cb47d0658cb4,0x7c1110658437400444,0x3e11144c97a0cb09c9,0xba32d05397a89b0a09,0x9414e10dd001e50539,0xa7105f029c2725f07,0x8000a73740029c41bc,0x4e8794bd300014e6dc,0xd9873cf60d9899cbe4,0xb3378106cc99e77020,0x54dd041b3086f00041,0xb3741195421ba00119,0xcbb0420b086e800420,0x7f2ec2863532ec10df,0x1682866d8dfc7bb43,0x98263f97d6828610db,0x1392fb85a27ed02547,0xb4]
set_option maxHeartbeats 0 in
theorem stopl6_87:stopL6 stopd6_87:=stopg6 (stoph 26 922 [0x85165f4b21a6eb8b32,0x3e2ae3c414345850d0,0x14343517269]) (by decide+kernel)
def stopd6_88:=stops 56 [0xcc28289f27ed10dcbd,0x96f6834a5bda041d33,0x68417c006a64f82450,0x3781f602d1bd22d17b,0x510dd9002d1ba02d08,0x2d5236cc00b46d80b,0x17636bc85d90d4013e,0x10db019028e6d8dff2,0x9024f9b9c113f9028e,0x60f727c1580689ce09,0xc86f90bdc81392f8c5,0xa3cf20694b704c832d,0x5808b704abe1e66812,0x79c08b1e608b5808d7,0xf304a843279826858e,0xcc12a32b9e62c904a8,0x30878254798207baa3,0x812a0a09e609502fcf,0xf9822c798209c963d,0x9c88ccf609c8e6cbe,0xc84378104e43867702,0xa10dd21b82086e8209,0xdb0f9821359e60852,0x35c10ce421b61f3041,0x427c142086b843c142,0x13439c10974af087b,11]
set_option maxHeartbeats 0 in
theorem stopl6_88:stopL6 stopd6_88:=stopg6 (stoph 36 884 [0x16cc3a1330e800e882,0xc74cf0e8c0c74f6133,0x951630e8c0c740e900,0x87465a18e91874a6b1,0x5203a603863a074a67,0xe9c4d799780]) (by decide+kernel)
def stopd6_89:=stops 56 [0xf8228b93e10f04d0cf,0xf83dcc5a4f83dcca64,0x235ca2e2f843ca2e4,0x7e79843c34a5b843d6,0x5dac0a082fcd7dc081,0x7b8116e082c25bee04,0x7e4f3dc08b3dcb011e,0x235d6020a09aeb010,0xb82fc9f580821ae016,0xcb208b726a82fc9f28,0x2100bf37834a0bf2dc,0x9edcb0bb300817e6d8,0x28cb7300bf26c402fc,0xd2a23cb7048a52dc12,0x528694b74518694b70,0x428694b70d2a284b74,0x810b2cf30d2b21cb76,0x829e10db9c0821b73,0x2f810808678245395e,0x29dc08408ccf610291,0x219c0840437810804,0x144086ec80410dd042,0xcc02086d980426b3cc,0x1c00207299e0a90436,0x6f028420d700b01044,0x40a44de0020736]
set_option maxHeartbeats 0 in
theorem stopl6_89:stopL6 stopd6_89:=stopg6 (stoph 41 422 [0x8183a403a7093cfcf,0x2063a06660750260e3,0x752066607540750075,0xc03ab08ae4a5d87540,0x1d595c3ad3bc3a903a,0x1d681d51de1a2013d0,0x4075e07071044c1d70,0x4af00a]) (by decide+kernel)
def stopd6_90:=stops 56 [0x402150e0008408cd16,0x2886e828420d60008,0x17608d70047d27e4,0x80047d37640008b9ba,0x28886c8000bb048ac,0x14235cc02a46d835c0,0x62536c86a6001b660,0x426b44cc028469980,0x23608d70048f27cc00,0x6fd236c0123e91b600,0x846b8008d82a489800,0x29ae00122a4d709382,0x8798004c8935c0022d,0x86e820e4843777020,0x29ae0c30410d7041bb,0x86bac040e535d60204,0x1b6089c210db154820,0x6b8228c8435c1196c2,0xba08cba10de1438208,0xb82330843741197c21,0xeb0105dcd718b82086,0xac040b535c55e0821a,0xbacc008d70451b086b,0xe0915610d704369086,0xb7b810436c1322c21a,0xb820b08435c107e421,0xd3dcb010444f702086,0x3ac041f90889ee0410,0xb0134088]
set_option maxHeartbeats 0 in
theorem stopl6_90:stopL6 stopd6_90:=stopg6 (stoph 70 285 [0x762008e0760075613b,0x2c3029e01c403b12b8,0xfe1cf81d9013e17fa4,0xf8768076a076807665,0x19e094876c06d85ff7,0x52162015000e280c28,0xe076c07440690068e2,0x76c076e06d867876,0x71cce1cd97f875c077,0x40ccccd2974a9061c0,0x901c9005801c8330dd,0x1ca018803a803ae03b,0x3b9033300580]) (by decide+kernel)
def stopd6_91:=stops 56 [0xa2472f8a3a3fb2347f,0x448e10de28e8427c1c,0xc3220c92ec7a23f839,0x21ae0c91979761911e,0x527ceee109f052830c,0x727c1920e527c19208,0x2d49f6478427c19217,0x648436c7a2109f0648,0x2f086d864421361910,0xd127c19251d27c1923,0xc926c3220c927c1923,0xad27c19232f26c3220,0x5d3e813635d2f81928,0xf10fc1365f02841363,0xd8b34be04590fc1366,0x1365bf004d8b34de04,0xb0a7977381365d830c,0x6601365d826c417c09,0x9f0009b0867826e917,0x66d8004d8837800f44,0x97c0013748db300013,0xe072826c21bc0e504d,0x6d800c18837830620b,0xa36d50d74bb3000306,0x8bb0459a546d998f82,0x16697608b58a8db58a,0x50864db164f0546daa,0x1c1]
set_option maxHeartbeats 0 in
theorem stopl6_91:stopL6 stopd6_91:=stopg6 (stoph 39 954 [0xc2b58cadf53afafcfd,0x5a59d7e79e02c19a6b,0xbebedb480582bd368d,0x163ca7259a6]) (by decide+kernel)
def stopd6_92:=stops 56 [0xbe0ab21b7c150b34db,0xa105f2a6858ebdc58b,0xde07d80546f48545ea,0x2a36e400546e805420,0xa99225c8644013e600,0xa00a84326daa649972,0x51b60156436d53254b,0x2a8b31a8aa2ec59201,0xd53264b954c972e46a,0x410db54d0bb541072e,0x45caa105d2a105d9a5,0x6802a0865aa885cc85,0x36802a106d83ec02a3,0x510d9900151b201508,0x22009b0c880546d805,0xfac5410db003e126c3,0x9b60a1166977c06ba4,0x508b34dbe00a11ae,0xc142d0b1d68af2c5df,0x1105d0285a1768af1e,0x6001426d028621720a,0xa1106d000508836c1f,0x8621b32000284d9000,0x58b349f2ba8026c002,0x3810fc9f04]
set_option maxHeartbeats 0 in
theorem stopl6_92:stopL6 stopd6_92:=stopg6 (stoph 87 958 [0x9e6db3d218e89ef2cf,0xd63ce34da9cfb7ffd3,0x38ed0f4da974db705e,0xacb3d58d279e6db3d7,0xb3d2af3f3dd0f8fbd2,0xeef25659fdf1b72bcc,0x3d36973e34dbe7a4fd,0x67da9b4fceaf8dfb3f,0x126cd93ffa4b1b7]) (by decide+kernel)
def stopd6_93:=stops 56 [0xb822e71636f819949f,0x22f71636c1160c32c6,0x4e822c413c08b9c4d8,0xe586d822cc13608b88,0x96962dc117b89b045e,0x9264b177c025a58d70,0x608f738b0436c9323d,0x7c5840433c4ba58af3,0x4ee09696107b081e89,0x58cf2c20219c584021,0x413e0c907d93c001ca,0x28e93e0c9104f0324,0x4f8326213a0c9904e8,0x9a44d8324c1360c930,0xcbcdb0c8832401b60c,0x4b1ae0115a4f832400,0x108b00103d1378004b,0x802c2010a870009696,0x15682149f0c898006d,0xbb8ab49f0728ab49f,0x7d936109f15682d49f,0x13e0c32c10d764e842,0xc72f7716086db27c2,0x8427c79e0db2f81b6,0xb080853784ba109f65,0x165197a8b133397a0d,11]
set_option maxHeartbeats 0 in
theorem stopl6_93:stopL6 stopd6_93:=stopg6 (stoph 78 963 [0xdb3779e147d8052332,0x2140290b4d59e02c07,0x7f78d0ad46fd685125,0xa6bd2528c87bc5d888,0x57e7685152d4d57db6,0x80a43d106af28d2545,0x69b7e8ae9a80523e95,0xe7d44ff67e615de5ac,0x47ed]) (by decide+kernel)
def stopd6_94:=stops 56 [0x588394bd0fa82c4bd,0xb107284375602c4b5,0xfb91043cd602c421aa,0x11e6882c25b9965616,0x1107e4f3dc88b3dcb1,0xba177684f8395a13eb,0xb86ed1043743928821,0xeb110214d7061a2086,0x8aa510435d6039511a,0x65b4410db270a2086d,0xa1d10435ca328821ae,0x5f4410dd32ea2086f0,0x5d10435ccc28821ba6,0xf4410d758177446b8c,0xd10435d62205a9ae2a,0xc210d732cac086b946,0xc441113dc8821ae882,0x7e42227b910434f72,0x2e6841cbd6528feb11,0x728fc2e51fc8ea109f,0xbb653ce2ec4c2109f1,0x32ec4c23912ece4b38,0x54ce2ee722ccba9c8b,0xbb9ccad2ce732acbb6,0xb94bb9ccb12ed95f38,0x196738b99c2e52ea70]
set_option maxHeartbeats 0 in
theorem stopl6_94:stopL6 stopd6_94:=stopg6 (stoph 55 979 [0x773c7f0a7487f75d2,0x7f4c05833c31d13016,0x3ae94affdd2853ff74,0x50f00b067e7bae80b0,0x920a2370570fe02c04,0x91b7fe1fd8f4a5d4fa,3]) (by decide+kernel)
def stopd6_95:=stops 56 [0x6d16a2612ee732d4b9,0x9673996e5dce130843,0x86d8aaccd25dce24d,0x5685ece5810db9c669,0xe0c3685b9735a17a78,0x5d980516e5eec12e93,0x9685bb2e5a1766d768,0x80d1725e8a1da16e51,0x5eb2f5a17acbb685f1,0x90e5d8c5da16ecbf68,0xb685b993c5565d8df4,0x4fb40fc977b9a17651,0xe1cbddc6821b68bb58,0xecc12fba0a449f0939,0x26ff0de45e8427424,0x7acc31fc40267e1bc2,0xa3f9774213e2412e79,0x5e92cc213e49d1f893,0x5e64fe02e797b80f16,0x36c97660545f97bb0,0xc8c130397b8198a5de,0x597b819925ee066397,0x18a5d94151865de066,0xcb0413e12d084f9425,0x231c417]
set_option maxHeartbeats 0 in
theorem stopl6_95:stopL6 stopd6_95:=stopg6 (stoph 50 985 [0x50fd31a24ba344efa9,0x1c3a55ee201483fc38,0x4a6145ffe974283ba,0x870a249b24e7b56016,0x513ff485074ac3c47f,0]) (by decide+kernel)
def stopd6_96:=stops 56 [0xde250882f87ee20be,0x105d232441742026e1,0x2e1105f120c417c481,0x17c8cb105f0b84416c,0x20b613e88086f23344,0x1a220be467882f8cd6,0xc66d105f0adc404379,0xc9bc225105f0e04417,0x782013210de0b78804,0xc417c8d5105e234c41,0xae20be10233086f19b,0x782c620be338882f91,0x1781c9105e04b44043,0xc416c0c3105f06ec4,0x27d608279608086f03,0x21ba27f8810dd13f84,0xcc2c27c50a109f5910,0x32e8c0e0cbb302252e,0x37b2ecc0de4b33038,0x981428436cc0decab3,0xc227cc2c26cc2c086d,0xb210435c2ef089f072,0x93e00a1a4f801d193e,0x93eccf10893e211666,0xcd1108]
set_option maxHeartbeats 0 in
theorem stopl6_96:stopL6 stopd6_96:=stopg6 (stoph 61 690 [0xbbc2cde1dbc39574bb,0xb2da6ba404f3beba43,0x761e281f115c3e103a,0x9002907f870f180eb0,0x260f88ae1d681f1802,0x38752069207ca07c83,0x21cd0fe8735d4a7374,0x400e000b025d01c0cd,0x19875]) (by decide+kernel)
def stopd6_97:=stops 56 [0x108a3649f108b34c9f,0xf80dc10db46d88449f,0xb961b603713e002c24,0x601607e4db01b89b01,0x5c06e086580dcb0221,0x1ba00ce24f80335883,0x6f000618835c006ec4,0xbc007ee20de008c710,0xd42101373789420041,0xc0090220da008c9106,0x241883380120c41b,0x5c220d6002e1106f,0x21034b3791960041bc,0x19aa20de008cd106f4,0x3c008378019ac41ac0,0x9ae20de008d1106f23,0xc088378019b441bc01,0x83783e2201326f001,0x20dc84201326f08940,0x83780235441b8011a6,0xde0066f1067003378,0x378019c441bc011ae2,0x1c096c2106b000b188,0xe4883700072440215,0x41bc003762010a8e00,0x6f000dd88370006ec,0x95c402151600cd91,0x620de000c310085458,0x30c41ac0018]
set_option maxHeartbeats 0 in
theorem stopl6_97:stopL6 stopd6_97:=stopg6 (stoph 92 998 [0x780b0155b9ee19d3a2,0x5167a5f3435d2c767e,0x1f79eae90a2cfcd369,0x1eba59c1c00f2da5bc,0xd96e6f20eadbeda59c,0xd72491b4a4ff1a20ee,0xc052083db4bbae90a4,0x16236eedc4ff0ab64a,0x520a9688ff5621d034,0x80520805208a96880]) (by decide+kernel)
def stopd6_98:=stops 56 [0x2010a6f15dc40214de,0xa0041bc00bca20de84,0xe293c001761c537883,0xbb0e29ac0059e4f800,0x66b8016782ecd7000,0xe0017611735c002eca,0x1184dc000bb08c9a,0x8dd33640046e9bb2,0x1c5470002ec6366ac8,0xbb2000714dc9000176,0xa48001193764001679,0xf05da2b20002ec38a8,0x20002eca068ac8002c,0x2328ac8000bb08ba2b,0x86e8046f93f20002ec,0xe0013f84dcdd003f78,0xa019bb10d500cdb886,0x80670c43359be02219,0xffb10dc00ce3886e,0x1c5c43740237e21ba,0x290264db002a9886e8,0x26602364d801c193c6,0x729b6011c24f9808d9,0x9b6007960b536cc006,0x6d980038136cc00336,0x981128036cc07c4132,0x209936c011041326d,0x9936cc4204c9b6005,0xdb0026b04c9b60050a,0x9905a9b71800264,0x6000e0cdb]
set_option maxHeartbeats 0 in
theorem stopl6_98:stopL6 stopd6_98:=stopg6 (stoph 106 1013 [0x6f771988a969d8abb7,0xc43b6f497a2b37bb,0xfcf07f407f2275cfd7,0xff80ff4487f8461fd8,0xa73c1fd17fd860fe40,0x20001ff86c3ff087e4,0xbb6f21b84011ffe8d2,0x3b6f01888c40221337,0x89d7080808060800,0x204880e080c4620282,0x73c20217fc36100c10,0xaa44092bb7874a754a,0x2440a20b248be2da7d,0x609102c288125b347,0x410341030361eba522,0x89fab881c57018c103]) (by decide+kernel)
def stopd6_99:=stops 56 [0xc004719b66000e0cda,0x10416a6d98008e332c,0x6f26d93bcc4236c01,0xec01b66000de4d3300,0x5026d981bd8032cc0d,0xe6d8014082d4db3108,0x9b66050b08d330019c,0x6d98008e136cc4205a,0x46d1801c8db30007f6,0xae6c9821c80364c00e,0x59b660033a4db30002,0xa6d98002af36cc0067,0x2363f935cc02cc16,0xd8d54db0011b06f9ae,0x536c0046c6aa698008,0x4c033b691960b30035,0xd8fe692260b3002d73,0x3c002360dfa4898008,0xf12fb72c086d806779,0x224fee0668436c23ac,0x165086ba36c213eb04,0xbdc19b2ed60954bb58,0x2cbb586092fb70584b,0x4c25d8b2772c36d618,0xe8d9084fee0e8977b8,0xc2c610d7061896c21a,0x2c0429b6cf3584f830,0x729b6b01ca16137b7,0x28708b8435f72c]
set_option maxHeartbeats 0 in
theorem stopl6_99:stopL6 stopd6_99:=stopg6 (stoph 90 1039 [0xd072c19c250a493a9,0xce54b9246d52e0fddf,0xb496921cd8d2a5c1fb,0x48be3660f2486adcf2,0xed752f45e71b2ff83a,0x19759fd1b28ada46b3,0x6cb42767da6edb5203,0x2016026fcacfc0c595,0x27d224b893ef42b31a,0x3a402c0e967863a]) (by decide+kernel)
def stopd6_100:=stops 21 [0xdf086b8a1c23210d7,0xb9b63171138435c62e,0x84fee1578436f72c0b,0x8436f72c05a9b66f55,0x10dbdc19b086dac12a,0x436d6182421bdb82c2,0xdbdc0f7086dac3058,0x10dbdc261086dee681,0xdb07b87e421b7b83a2,0x75604e421bcd03f210,0xf9ac086dac14a843]
set_option maxHeartbeats 0 in
theorem stopl6_100:stopL6 stopd6_100:=stopg6 (stoph 32 810 [0x8038020e8038052cdd,0xe7dae883c3a1c3820e,0x51d107c4877200b067,0x3c40058033333c3d,0x15d1080107849442]) (by decide+kernel)
def stop_d_6:=((((((stopd6_0++(stopd6_1++stopd6_2))++(stopd6_3++(stopd6_4++stopd6_5)))++((stopd6_6++(stopd6_7++stopd6_8))++(stopd6_9++(stopd6_10++stopd6_11))))++(((stopd6_12++(stopd6_13++stopd6_14))++(stopd6_15++(stopd6_16++stopd6_17)))++((stopd6_18++(stopd6_19++stopd6_20))++((stopd6_21++stopd6_22)++(stopd6_23++stopd6_24)))))++((((stopd6_25++(stopd6_26++stopd6_27))++(stopd6_28++(stopd6_29++stopd6_30)))++((stopd6_31++(stopd6_32++stopd6_33))++(stopd6_34++(stopd6_35++stopd6_36))))++(((stopd6_37++(stopd6_38++stopd6_39))++(stopd6_40++(stopd6_41++stopd6_42)))++((stopd6_43++(stopd6_44++stopd6_45))++((stopd6_46++stopd6_47)++(stopd6_48++stopd6_49))))))++(((((stopd6_50++(stopd6_51++stopd6_52))++(stopd6_53++(stopd6_54++stopd6_55)))++((stopd6_56++(stopd6_57++stopd6_58))++(stopd6_59++(stopd6_60++stopd6_61))))++(((stopd6_62++(stopd6_63++stopd6_64))++(stopd6_65++(stopd6_66++stopd6_67)))++((stopd6_68++(stopd6_69++stopd6_70))++((stopd6_71++stopd6_72)++(stopd6_73++stopd6_74)))))++((((stopd6_75++(stopd6_76++stopd6_77))++(stopd6_78++(stopd6_79++stopd6_80)))++((stopd6_81++(stopd6_82++stopd6_83))++((stopd6_84++stopd6_85)++(stopd6_86++stopd6_87))))++(((stopd6_88++(stopd6_89++stopd6_90))++(stopd6_91++(stopd6_92++stopd6_93)))++((stopd6_94++(stopd6_95++stopd6_96))++((stopd6_97++stopd6_98)++(stopd6_99++stopd6_100)))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA (LA stopl6_0 (LA stopl6_1 stopl6_2)) (LA stopl6_3 (LA stopl6_4 stopl6_5))) (LA (LA stopl6_6 (LA stopl6_7 stopl6_8)) (LA stopl6_9 (LA stopl6_10 stopl6_11)))) (LA (LA (LA stopl6_12 (LA stopl6_13 stopl6_14)) (LA stopl6_15 (LA stopl6_16 stopl6_17))) (LA (LA stopl6_18 (LA stopl6_19 stopl6_20)) (LA (LA stopl6_21 stopl6_22) (LA stopl6_23 stopl6_24))))) (LA (LA (LA (LA stopl6_25 (LA stopl6_26 stopl6_27)) (LA stopl6_28 (LA stopl6_29 stopl6_30))) (LA (LA stopl6_31 (LA stopl6_32 stopl6_33)) (LA stopl6_34 (LA stopl6_35 stopl6_36)))) (LA (LA (LA stopl6_37 (LA stopl6_38 stopl6_39)) (LA stopl6_40 (LA stopl6_41 stopl6_42))) (LA (LA stopl6_43 (LA stopl6_44 stopl6_45)) (LA (LA stopl6_46 stopl6_47) (LA stopl6_48 stopl6_49)))))) (LA (LA (LA (LA (LA stopl6_50 (LA stopl6_51 stopl6_52)) (LA stopl6_53 (LA stopl6_54 stopl6_55))) (LA (LA stopl6_56 (LA stopl6_57 stopl6_58)) (LA stopl6_59 (LA stopl6_60 stopl6_61)))) (LA (LA (LA stopl6_62 (LA stopl6_63 stopl6_64)) (LA stopl6_65 (LA stopl6_66 stopl6_67))) (LA (LA stopl6_68 (LA stopl6_69 stopl6_70)) (LA (LA stopl6_71 stopl6_72) (LA stopl6_73 stopl6_74))))) (LA (LA (LA (LA stopl6_75 (LA stopl6_76 stopl6_77)) (LA stopl6_78 (LA stopl6_79 stopl6_80))) (LA (LA stopl6_81 (LA stopl6_82 stopl6_83)) (LA (LA stopl6_84 stopl6_85) (LA stopl6_86 stopl6_87)))) (LA (LA (LA stopl6_88 (LA stopl6_89 stopl6_90)) (LA stopl6_91 (LA stopl6_92 stopl6_93))) (LA (LA stopl6_94 (LA stopl6_95 stopl6_96)) (LA (LA stopl6_97 stopl6_98) (LA stopl6_99 stopl6_100)))))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:5621=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 147 147 5621 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=5621) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 56 [0x49f043852fca0e14bb,0xd1fd9ea3fa61f800e1,0xe082e25b820b897e3f,0x897e682e25f85c5116,0x5c4213e002e24f800b,0x10997e6f71fd9ee3f8,0xf8010997e684265f82,0xf23f884c213e004264,0x394bf67e8becfb1fd9,0xccbf2508fe6f91fcd2,0x828f0f90067327c119,0x7a03c3c374178787ef,0xbc1fbe011a5e82dfc1,0x978447a8225e0f5044,0xf5344bc1ea689783f4,0x78374012f07e92f178,0x303e0bd25e021ba009,0x7e825de0fdf00eb2f4,0xbc1ba017783f4d2ef0,0x17bf05eaef010dd00b,0xd05e01227e835fc17a,0xbf3c0bc1ee03c0244d,0x3de0dff5e0]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 153 147 [0xf22953212f9adfafd1,0xa74f929d270acdb965,0x963d2d49bfd6f297d5,0x71fedda800f09d8940,0x5d6dcffb72c06108db,0x754a02e1e91fe5f429,0xe4d2f29dbaf6003c1b,0xca86b27423449c9d2c,0x7d947577a960280aed,0x54f1f70c9ca5a70a2f,0xd3127275c327f4ae1b,0xc00f1fb10bb2bc6f45,0xd2f6dedf52edfd1fed,0x3429edc00f0a56e4ef,0xa20140576e3414544]) (by decide+kernel)
def stopd7_1:=stops 56 [0x186f82f030f7b1e0bf,0x119d4bf078f827c078,0xe08197e0fd045652fc,0x4f82f010df000bc1b,0xbfc3c13eabc176167f,0xf05df84410df01e111,0x105f60f05ff8685fce,0x6e4ff8845f98f05df8,0xf110dd01e041bc002,0xb66007836cc00f06f8,0x1be10901e0df01e291,0xf942ec2cbe0bf01e21,0xff2fda023fb3fc7f1f,0x99a62f800ffc9f043,0xa3f928c7f25184ccbf,0xe13368197e6fb1fcaf,0x997e133285f84cc617,0x4cd116e082665b8209,0x5b9a09996e682665f8,0x2664f8009997e133bc,0xa1951c5f04cc213e00,0x897a195245e8655e17,0x654f17e19504]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 164 184 [0xa965a06b7017820140,0xdcae9a02806dfff56f,0x140da0140ea014036,0xaca77de658f3570140,0xd80a011404f0d01407,0xeb2664d7761c0501,0x3c27aba24dde65805,0xdaa76cac9014076450,0x935e6980500f365626,0xa01404f0000066b28,0x9bfdd6acd926185250,0xc7e8649964bd57e97c,0x9645ff6df483b797aa,0xc7c397f2b44c58ab31,0xc83cd072564de9872f,0x6f02580e2ac9bcbe41,0x4452c8ced8390e53b2,0x3ef062154bfa4c5d63,0]) (by decide+kernel)
def stopd7_2:=stops 56 [0x8fed051fc32a30bf,0x5f0cade2fc32a68bf2,0x97e7e31fda123fb41c,0xf4a17e17d185f9e0be,0xf85f5117e082fa5f85,0xfa5f85f6f17e682fa5,0x17d084f800be93e002,0x8fe389445f8e24117e,0xf06ff1fc712009f3f2,0x1c7e127438fc74f071,0x45071f4e860e3e973a,0x79d0e2c7f027438fe7,0xac7e098dd17c01d0e3,0x60489f8b9d563f1d3c,0xeab1bc09d563d9d5,0x97ae824a5ebaac10de,0xd3c3f5d14787cba0de,0xe0648bd00e9e1ba09,0xf416e49d1fa4933a3f,0xba2f4196e8bd05bba2,0xe861fa48536e8fd046,0x4112747e927450fd24,0x8fd24e911ea0893a3d,0x1a24e]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 204 218 [0xe428ebd2f2993527d2,0xabf6dd38f35422f44a,0xe31571947194651c6a,0x1c3e48393d4636e42a,0xcbd91d612a3641cb2,0x91ab56937de909d14d,0x72b6a88df7146c4f46,0x3d59bf52a2ae88bfe9,0x268d1d353d555a6dbd,0xc8400f0a6ed668fb4e,0x89a8b8ae0cacbede29,0x8a775404b0adbc4696,0x960a5ae2c4d73b1a6a,0xaa22edecc37b24f939,0x4d4e50ab7ec8dcd176,0x2f043eca0211e8d17c,0x71c68f23783f1c79a0,0x17c8bf63e3fd20e44a,0x1cbe1cbeb44798b295,0x393797b34a]) (by decide+kernel)
def stopd7_3:=stops 56 [0x3f493abc7a9a24e8f5,0x410dd0049d1ba0093a,0x8605d17a3e35c5e927,0xfd3cb9d1fa0eb745e,0x73a3f573a287eae743,0x9a5ce8fd5ce911fa09,0x1ba0173a3f573abc7e,0xb745eae7410dd00b9d,0x4e81227e835dd17a17,0x3a0489bae910244fd0,0x8a1f6c1d17ad0b1fc0,0xffa745f9e04e8f73ce,0xe861fcd0d1fc01e746,0xf7590bf082ba2f820a,0xc447b827430f7b0e8b,0xbd6878fe01d0c37dd0,0x2e89f054ba2fc2eae8,0x6f8345d17e7011fc1e,0x5ec7f2bd822fc03a28,0xbe04e921fc08afa5f9,0x9d17e08196e8fd7490,0xf827410df0009d1bf6,0x74cbf1e9ba2f5a223,29]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 182 213 [0x8b81c116010c08ddb,0xe08d008c808c05f2b6,0x43c046c6f03d47690,0x860f87047804740470,0x55d06363edfddbc66e,0x3f6d37b4da3c11f23f,0xfb4608080900ac0612,0xc122038c1212ab469e,0x490048c5602e139838,0x494040803d8b701700,0x518206646049c04980,0x486c1043830250270e,0x820a02542b04a40e09,0x2ffa697dbd5874eac3,0xe3fd04b06f04b004ac,0x25a023e02221260e3,0x806d1e8260025e025c,0x97007c0096807b8070,0x69b19b181f2025e1a0,0x2c0fb0d03e804c436,0x4609907d8dd5f4b03f,0x1330830264167d89b,0x86341350b0c1340113,0x12010900eb00e208b1,0x1370136012a012001,0x811820c026616ac05e,0x9b8083809b17ffa08,0x3d36de3f4be0840]) (by decide+kernel)
def stopd7_4:=stops 56 [0xdd17cd131fc2cee89f,0x76a9d17e183745e826,0xbd68a8ffc1d13ea9d1,0x488df0a5ba2fc162e8,0x7cd171fdd22086f807,0x9d176e858a5eba0839,0xae8bd68c8fee9a17f3,0x417c5811ff03a2fc77,0x117e61d176ea217ae8,0x403a106f1604013eea,0x8db3001d1b601d4437,0x8df08480746f80754,0xf221ba2f5a363f8075,0x7cbf1ef942ec2cae8b,0xf960c7f003df27c10f,0x614bf241852fce0a3,0xdc10614bf0c29c2fd7,0xa22dc30a58bf041852,0xc2de2dcd0614b70c2,0x4bb0c28427c006149f,0x9154d17ed1d1fd0115,0xd211fda3e2f]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 201 227 [0x6d36dcd8f31fa6cdb7,0xff66fade6edcdb78ff,0xb7fa1f8f74bfea63e5,0x90808a0f46dabf562c,0x22a1a4d46cd3270e0,0x74e1c11609a8d30244,0xdbb56de1c1170d32,0x1dc17799655d9b5c05,0x79864e1c3824602300,0x79b6f0490046834d95,0xeb80a0072039d82703,0x236177827018676de6,0xb9bcd801e0272024a0,0x8de02786cabc397624,0x5d8d97e09d0093008e,0x237b7824e023c3795a,0xf36df1a75718274027,0x3480a8027607a7dab8,0x698c13d013c005423c,0x4da5f57fd369704f8f,0xfed31e5c140013f1ff,0xa19ec142121e0a0892,0xaa02762750154360,0xa0009e190f49b827e,0x3f3afb013caff60a08,0x64bef20a21ee]) (by decide+kernel)
def stopd7_5:=stops 56 [0x4bf042652fc4caf0bb,0x9949f002652fcd099,0xfc66208bf1328427c0,0x231fc662689f198962,0x52eda4a3f8cc4013ed,0x9e1c3e7b06f4bbec12,0xf80ecf0db05d9e1f7d,0x4bb0c3efb262f9a4e3,0x2b1fc42fd8bb6948fe,0xfd776187df607597ed,0x87ec5f8537b176d2d1,0xefb0c387d839fb13e0,0x642ec353d8bb3838c2,0x1e60bb0c3eec762efb,0xc4479f61858fb05d86,0xec32f1e66bb0c3cfb0,0x2efb0c086d80ec30db,0x8f62ec277d8bb69794,0xcd76287d82ec50fb06,0xdb01d8a1b603b143e,0xb163ed002ec7df6281,0xc2d3d8bb406bb1b683,0x11bb1768007636]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 150 325 [0x54501388f2947db697,0x6fef2924a73487da43,0x27f438f29bf6192492,0x7dc7fb7fe50a8f22f5,0x57b4da92ea8f4f6fbb,0x43c934963c3c93ed58,0xa563d25c83c9580a82,0x5d298f2e42ffa55973,0x91492db249243c9356,0xeca8e9a83d26e9402a,0xfeedafc7da5cb5ff65,0x521cf0138b6a8a51e1,0xd25ed298f4c787da6e,0x157809e26bd3e]) (by decide+kernel)
def stopd7_6:=stops 56 [0xc197e4a51fc94a08bf,0x17637c176c87d822,0xa65db4c47f05d821be,0xeda663f859fb13fd83,0x7ad351ff87627d5762,0x821be14bec5d82c7b1,0x85fceec5db4dc7fec8,0xbf10af62eda723ff66,0x5ef6105f0f947fc1d8,0xc3e5004f98ec5df688,0x86ec801d8dd01d841b,0x69d8fe6007636c0768,0x848fe5851fc577d8bb,0x9f0438d2fc71a50bb3,0x238bf0828e2f800e34,0x846a389f0aa8e2fc4a,0x4381567b8e0558a3f,0x10505597c00702acdf,0xcbf1338fe097055976,0x47f0aa82acbf12882a,0xc33e2f867c1564f855,0xb7040ab2fc46a0ab27,0x102ac]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 262 338 [0x57c0f2fef58fc94797,0xd815f2be5e3d36a6d0,0xc79136ce1e474926c5,0xb2fb92c7fb494db4d2,0xa1e9d63ce8e4967f6f,0x9226c50f0f4fbf692f,0x20ae85944da3e3d21e,0xf8f491368f4fb0fca5,0x64da24dde9375e7e94,0x5804809e07d7a52505,0xbfaf3f49b82b4279b0,0x469056c22dde0b006e,0xcfd2549e1c6c15c083,0x5844a4dc04f3eabcd,0xb200b08182c602c427,0xc402c202ca174fdca0,0x163016613f50590c82,0x44c7807c02d0141670,0x82d602d47b3fb7d05a,0x9d682d44fc16c339f,0xf02d202da02d802d62,0xafe7e0b716d20b6878,0xb880b811f9a416f13,0x1504c3f63f3b60b90,0x17400543d05cc54df3,0x5c005dc4c17601750,0x5ec05e84c17901783d,0x17d017c15f7501500,0x23c1810180017f017e,0xc4c182017801740171,0x3c1860185130610060,0x61c05e805e405d476,0x260c400c200bf19f53,0x63278f02e46aff82de,0x47fc1870182017b017,0x18b018a13062]) (by decide+kernel)
def stopd7_7:=stops 56 [0xcbf055a22dc15658bf,0x2ac9f000ab2fcd02a,0x558334bf0558427c0,0x8bf2c38e2f420638be,0x628fe2558e2fce1a3,0x40337c10e2019ee388,0xf042092fce1e3f801c,0x38be0020927c41258b,0x14628fe0bc8e2f427e,0xe0a32f800e0519be38,0x20a32f46660a32f427,0xe0f30519761791f42f,0xa32ec14628be1448f,0xf040a32fde028cbbd0,0x8cbf340a32fc14658b,0x146109f000a327c002,0x8ee8e71fc1460cd2fc,0x3e1591c5f34f45f473,0x47f00387aa6fb4fc71,0xbb403d52eda862fb50,0x628be343d52fc7ab70,0x5f820b597e38f1fc2d,0x117e16b2c5f82942d6,0x2d64f85ad]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 227 396 [0x9bedff4d57ada27ffd,0x2a69846dea92f4bd1c,0x7f95f442202a85190b,0x26595f465b202a859d,0xedf44a68db1e680aa1,0x6803e0b69510fb3f24,0x5a7a01540a6a8a7fc8,0x229a6fffb910cd1a4a,0x536df403b1ab2402a8,0x3c530e3cbe855aaca4,0x8ea49869df17a50f4e,0xa4acb756889bed5c78,0xd21a24af668b8f57ed,0x18be95d3d7a57458cb,0xbf27a56632bbafa764,0x307809c08abb4804e2,0x32f5ffe750138b7288,0xe9c7e726fb0a0138b5,0xa09900765a9fa56db5,0x98926b48ebd22e2202,0x24f4aba480a8108da4,0x1eb2804e0b686d]) (by decide+kernel)
def stopd7_8:=stops 56 [0x4bf0b7822fc2de28be,0xa22fc2de58bf0b7829,0x3e3e71fc2df789f0b7,0xe5891fc4a63f85bc01,0x1fb2fc507ecbe1128f,0xf341fb27cb07ecbf04,0x70a3ea80a2f8007ec9,0xc28fe1458e147d044c,0x1c28de983851fc2591,0x5d070a37ba0e147f6c,0x47d3c1c28fad03851f,0x147f1e1c28fe0408e1,0x3851f43070a3e860e,0xe900e147d141c28fa8,0x28ee043851fc3855c3,0x910a3f87161477021c,0xf0ebc28fe343851fc3,0x21bc0070a37800e147,0x698e2ec25e38bb1c28,0x6c1681c7d92d038f90,0x1c5d849471760340e3,0x27838fb7838e1f21bd,0x717c2eb1fc03c1c6d8,0x42c717e98]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 294 475 [0x33fcca7e433f5a1111,0xaab65b43ec5374a68b,0x49910629f9254d2659,0x14445883222c5962c5,0x8a5115dc42993566ad,0xfd088ad169c4919230,0x4ffdaa20c53f5a29ac,0xccfc831254d1b69fad,0x90da25b485369252e6,0x212dadf9354d37e254,0x2252157d56894bb3c6,0x4403e0a569007c5a42,0x25ca28c558bb1c648a,0xda5769080765a42222,0x5f7b2e2369088a1621,0xde76c36ed7518636c4,0xc5a8662d6fb6cce588,0xa9192b466d4c5171b5,0x5b46d8eb21646c9584,0xf9469a3b6b656dfda9,0x7a8db1486234c454b7,0x2cb6dece18eb7062b4,0x206290ab4fb4831762,0x18d2da40c5effa8d31,0xaca92969c31162542d,0x96de356ee4a25a2764,0xb276f1896de57e97ac,0x75fa49914b31e4b772,0x4fedf758c8d2b]) (by decide+kernel)
def stopd7_9:=stops 56 [0x1be0890e3dc11a38bf,0x2ed1c5f16347f00487,0x17e2b11c5f885c7176,0xb4df043815a7b86fc7,0x21a38be6a28fe00702,0x38be2c78fe0170e37c,0x1ce389f0a68e2ec182,0x7d866471760071c37c,0xb60811c58fb040811c,0xe3dd80e2f40020471,0xf8e0e897fe8717e781,0x38bf0bf8e2fc01e1c6,0x800c1c6f821838f7b0,0x761a91c5d841460e3e,0xe3ec2fe3071f79071,0x3043071f7607177606,0x23cc60e2c7d821838f,0x1838f3343071f63072,0x60060e3ec60ebc799a,0xa7d8c1c10db003071b,0x8e2ec17238b9183819,0x2c01c7d828038fb071,0xe00e447dc01c58fb05,0x6c0071be0200e36]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 286 243 [0x640a41328584c6117d,0x9a0099c34a41330ec2,0xfa135813516fb09a40,0x2df426e1309b409b02,0xa026802700becfc26f,0xdc04d604d21426d026,0x4e21a9db84e004de04,0x4000130e3ca4138918,0x6df4273025e0d09c8b,0xd009cc09c8b4d09d03,0x2613a96fbb405c2309,0x1684ee26ff844804ec,0x600aa04f45a13c813c,0xc27d027c0a684ea04f,0xa23d09f0089806747f,0x4fe4fedf427e022701,0xe04fc04fa033c00aa0,0x8ff82d427d9fdbe84f,0x9b1e9015408a02e0b4,0x45400a87bf730a004,0xc4c2821202a198502,0x1214289fa14211e90a,0xa1cf422b028608054,0x300a2c0a280a240a20,0x2c028e028a3d0a340a,0xff8520051e17774c2,0xa4420a140a0856140,0x29200631308b808b4,0x2f028b02941fff4293,0xa04601bec0631ff4c2,0x188e80c6279852c052,0xc6046405302614b81,0x9b12031814d014c9e8,0x40814f014e8ac29c02,0x119814f8402a814601,0xa81490031815081500,0x9811a014681e02a814,0xaa054626151014b014,0xf52152868548046a00,0xa00a9c0a9808d80150,0x3702aa0b01040aa40a,0xab00aac0a98f42a402,0x5aac2af130ab80ab40,0xa80566056405620560,0xde42b41215386db480,0xaa00ad80a94b42b51,0x380ac00aac01380adc,0x38c5b901]) (by decide+kernel)
def stopd7_10:=stops 56 [0x1f400a0e37c1e2389f,0x38bb09d8e2ec27e507,0x838b1f608a0e3ec1a2,0x6c0141c7d9a2838fb2,0x34fb283821b600a0e3,0xc58fb400871f650703,0xb48e2ed01a1c6da01,0x1c5dc61c5da00038db,0x1f60b31c5dd41c59d4,0xe1f60a51d70fb043ae,0xeb86d8e4570fb1c5a,0xfcb2608bf042672fc0,0x8e465f8bbc7f042ef2,0x8fb1c90be043921fc0,0x58f7059071f6082863,0x438df052821c7b821c,0x765a11fc10e086f800,0xdf052801c6f874c71,0x2c5f859c713e0a51c1,0xec4323f8864b17e5a3,0x38b1f6a87176a87163,0xe2c6f822c71637c142,0xbe391163df80e27f80,0xe2c10df0038b1]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 319 696 [0xd9b69b1f6ab0138b53,0xd20f88aabfee486d37,0xc04e085e2f4bdb4beb,0x9c13d3f6afc73caa,0x7809c00000911c4e37,0x9f913c5eda02716d50,0x67e45f26445f14ff31,0x888ceaf9f92d119dec,0xa2ba123b8abc925986,0x21112438db1b67a9ab,0x98ae89aeb73c84496e,0xf2aa26f8b3aaca3cc7,0xa7483ee8ad9fe77453,0x9f92fe22ed46d3f6ab,0xa6f455cfa5d9618f25,0x69177a45cb382c6c7d,0x45758563e0a5a6fcba,0x249c9b7295cb4f1631,0xdbdb125c4bf1d7c87f,0x209342459633668ed8,0x28b4e737a455f35160,0x255f3547ea678d5ff7,0xafb2b7f7530dc3695a,0xdd9ce6cede18b3e7a4,0xc8a8d2e662cb9ab3ad,0x143599151b9b6a78fc,0x9bd06f73f4bb8d2e62,0x3f63cb1967745eda3e,0xa5165674d8db63d54c,0x3dd4cf93f4b696795e,0x56cff3b4bd4a2daafe,0xaaf3cae32da145494d,0x4cf1b9fa69ca472bbc,0x1bcfe4b566e2c4775b,0x5a997450d1d267c9e5,0x2dce6aab]) (by decide+kernel)
def stopd7_11:=stops 56 [0x4717a0db1c5f165c7f,0x3911be14b1c5d82c,0xe2ec7223f8e4410df,0xc7f1cd0bf1cf8e2fe7,0x99dc717e2151c5d9c5,0x47082f81323fe01c5f,0xc7422fcc0e2ec7442f,0x3e0070264df0f88027,0xe37400e106f0004c9,0x1d10dd003a21bf200,0xb66000e36cc001c6f8,0x1be1090038df003a91,0x2bb1c5da3a47f003a1,0xe201714c7f0594717e,0x3902fc819d4bf2098b,0xf203fd2fc8351cbf2d,0x2fc2e20892fd905c4b,0x3dc2e228f2fc4de171,0xdf20171447b8220171,0xfc805c421be00805c4,0x1b2fd1d640bf6a4902,0x10d9ee4043670fd642,0xa963f9010d8437c110,0x8eb1fd]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 297 689 [0xe4c306095cc0540d8f,0x1838172046fb3278dd,0x61217b74dde34a1840,0x30a005434b3a6ef478,0xb830a0309030703060,0xeb24bce8610079e649,0xcec9cff430616663c,0xc55f061a7a9fb3f0c3,0x99830e331f3f0b2838,0x7d9fa61879959d9f9b,0x9b6c8c18806477b3fb,0x47d5e7f3f2738d8f9f,0xf42be0cb187dde7a72,0xd3ff67f8d8c2e4e7e5,0xc36260c449f859a155,0xf8314031302bf03120,0x18a88ff57d535d393c,0xd61b0b4fc04f0d9b3c,0xfc31602c008bb3b6a6,0x3fca77443d6d7373fa,0x3cf831127f5fa17caa,0x8ab3b6a6d618ddeef,0x19e7d3f47f831702c2,0x1ee361cd8586156c4d,0xb629bbc7974fd0be55,0xb9299fd7742c408a33,0x227e85f23dca770788,0x602795cddeaf3cb831,0x7e618319031815e263,0xee0b049f8636063415,0x31d031c03132d3cb91,0x630062e062c19648f8,0x91bef67e6daecfcd28,0x6a18f1edbd7aebb651,0x880c842f864037863e,0x4358edc05e0323230c,0x58fd864c1619296c32,0x648063c0650064e47f,0xb78652063e6b1864e0,0x948194019281900dfe,0x1911abb0c84d4bf6e1,0x58c05e2dc65abecbb6,0xa6db0cac0ca8d405e3,0x6ea9650c]) (by decide+kernel)
def stopd7_12:=stops 56 [0x8b70421b2dc1086cbf,0x36109f0021b27c4368,0x4b8e64bb201ab2f84,0xf82203993dd90e64bf,0x2fc12ec8bf00407326,0x40fb6a6902fc12e0e1,0x1da5f8bd4817e09780,0xc80437c1025c81ee41,0x97185d825c1025d825,0x76097285d825e01760,0x7a97e097b85da004b9,0x4ba3b4bf17a8fe0971,0xb96e0812e5fb53c7f0,0x25d116e0972c5f8204,0x5f025c213e0012e4f8,0x1205fb544817e4020a,0xe19f204f8554817e25,0x5f90341565d88d4813,0x597e0ab07097ec8156,0xb37c1100559ee26f05,0xbf200ab086f80200a,0x1034bf6aa902fdaa64,0xc81c25f822040d3dd9,0xc8fd2090be20c921fc,0x8320639fa13120]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 234 812 [0x4aad3a72e32a7d4bb7,0x57ffddb1f636fb36d9,0xa56ca805502bd9d3fe,0xb769625fb765f17b6f,0xbcedb85cb56fd9659f,0x3c873990e76c63ed97,0x8795b2cebf31c9a9e6,0xf4315656e767d1b46d,0xfb6ee4eb87bd1b6acb,0x1362ade9a6ceddc3c6,0xecf3ffa95c9c9db727,0x167d14ed9adafa24c2,0x5928c6dbbab93b7757,0xb3a8a24c51805535b6,0x525ec03e028ab2f59d,0xf477b3486d93cbc56c,0xedbba66dec86d91a22,0x513ffebb3c74f555b5,0xe1a6a9ada20de9d3d5,0x5976f322c56c93edf0,0x8c6d8dfddecacdadda,0x7979eb16df8db212f5,0x86dc05e26a31cf90db,0x6a]) (by decide+kernel)
def stopd7_13:=stops 56 [0xcf7200c72f48031cbf,0x6457876d917e419020,0xc811257b204497e1db,0x97e1fd645f89bd917e,0xc911eec851e5fb2136,0x8832086f8020c8df20,0x2c8bd646752fd9242f,0x59031cbd640c72fc26,0xd645fb239497e0c71f,0x2fd9099cbf0ee8fe1d,0x832dd9020cbf6472b,0xf1b1b22fd916bcbf64,0xc8bf645b12fd90e6cb,0xc8bf24c8bf64f0bfd0,0x2fc33ac8bf6470bf5c,0x90c2fc102c8bf64091,0x952fdb322fe0322fd,0x2fc28ac8bf6450bf64,0xf640d52fd95c2fd032,0xf65f0bf34c8bf6458b,0x1fac8bf00c89f00c8b,0x190427d9042fc]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 264 887 [0xa7274405e3d2a722cb,0x6cb58cadabb724c590,0x966157b5f56cb31097,0x4458c3176cadabca8f,0x6c9d34c22029194f5f,0x347f3e02904589d34d,0x75d465adfd3b34d6c8,0x8a3648c25470896d5,0x9a2eab52f7b5b80bc1,0x1658878fa46b710178,0xe922648cafd280bc65,0xcbd21748a680bc0642,0x1b1e15efd17622fb12,0x18dc35184b1ce7dd99,0xb6aedceb0517d2f4ab,0x112c80521835b9e62f,0x29d44c402906183aa6,0x520e307275235b12c8,0x3ea31f2778b22c4280,0x12cb37bd538bea65d4,0xe29f732fba9097fb21,0xa42d6b7ac623eba45,0xa0238fd8844b5cce88,0xb98395b3266ccedd36,0x1306a211011cb64aa,0x6011c6a8ed4e80985b,0xb7676c1f7eda809844,0x1baf5465799b]) (by decide+kernel)
def stopd7_14:=stops 56 [0xf76ab902fd90334bf,0x37c3b60881ce1db044,0xa93e5a9204f876c804,0xf0ed822bdab23f9025,0x2f8136401c27f12d45,0xe13edab640bf04d90,0x1c27d86d481761b520,0x384f7106902ec41a40,0x9f107900709bf3080,0x13e28d200e137c41e4,0xc25782241c25f8a348,0xc25f89bc1c25f82241,0xc25f83844da5f87f41,0x84f704401c27b8a3c1,0x437c0100709be41103,0xe1b51ec36a3f900708,0xe12fc60384bf1078b,0xd0384bf06a8384bf40,0x3dc823bcbf070fc2fc,0xdf0440112738220089,0xfe8ef04497e4011210,0x40892ff40224bf2d98,0xbf0449c2fd70224bf2,0x52fe00224bf0448244,0x224bf044dc2fc11209,0x40892bc10]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 234 986 [0x8736c46ddb8f5011c2,0x425606f71ad6fbd858,0x61f9363ceb37dad802,0xcaddb9646d90e73f9b,0xf719bec862885e8c4b,0xb23efa88be21cc888e,0x1b6d5b451847247724,0xee7788abe8b3129c59,0xd6512632c4bf10e495,0x48225f89deb658eda,0x6b6439b67575ec81e0,0xad12acf515f5ece37f,0xf7f18df3b7c677b6cc,0xcb596a8ab6418bb1e6,0x98eb008e3d7d7b2f56,0xac71804c2ddb4add45,0x36ba6f5fd69b1e9592,0x48e82bd4faabffee4b,0x1cef6c9eadeb1c7f3b,0xed8d4510bd9ca2bd9c,0x6e56c5501504f32f63,0x50e5adb22c4efed63f,0xdd4628f95b7af40543,0x6c4aaeb6597e656c86,0x2af7945]) (by decide+kernel)
def stopd7_15:=stops 56 [0x49f044962bc11258bf,0x842fc1fa0892fc0022,0x201072f8112109f044,0xcbb207902ec83574bf,0xc74bf2d6902fc816a,0x2026f3dc3fa26f27c8,0xd0440f72026f086f82,0xe41abe5f89e4817e1f,0xd13e1fd2c5f87f4117,0xf13c8fe1fd004f87f4,0xe08809b4f714789b49,0x26d2fc109b4bf6b08f,0xf20d632fc009b49f2c,0x3cf7207352fdaca40b,0x71fc80a3c21be0880a,0x2f84763f9011d97e73,0x1de40bf2012f2fc862,0x7d92d040fd200d32fc,0x111ee0b4103df41028,0x83c387e80d040dfd04,0xfe0041e1be0883c3dc,0xc817e0cb205f922098,0x9004697e40a3e5f842,0x89103dc910387e]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 171 1052 [0x64d45ecbc92ad8fb2f,0xe7466ef380472d946b,0xc09becf5ef3adc7b7d,0x1adfa7c54d5d441804,0xda4ef09d6273bd9a27,0xa06277ad95b2778ad,0xaa2ad95252d3d4d08d,0x2f2d79f00480ab792d,0x11ce645979d6c0120b,0x9abcd798e959618dc6,0xee7ad987d6f36ed95b,0x56c8295b792cbb76f3,0xc6fec239f8c9d25ef2,0x5b1b644f10db24908a,0xb1a4a8a2f6bea6bdd5,0x6fac28a9aaeadbd655,0xabed20e2cadeb1a45d,0x493f3862f5db28feb1,0x143]) (by decide+kernel)
def stopd7_16:=stops 56 [0x37c012206f9a2440f7,0x8137cbf6b38fe48804,0xacbf5c40e1fa4df1fc,0xc4111ee097103dc803,0xfd710086f805c40df5,0x37385f92ec7f25d9c2,0xc3dc46e3f9011b97e2,0xbf04390387b8a4c81,0x2070df043902dc10e4,0x390386f824c813e093,0x380913f41ce409f07,0xbe4111c3dc110387b9,0x207b903810df0040e1,0x411e25f9cec7f0419d,0x902fc2f640bf4788fe,0x200913dc1ae40bf0f4,0x80244df20881227b82,0x409037c1020481ee00,0x85fc817e1a9205f800,0xc3dc110187bd8205f,0x1810df004061be688,0x3c7f201cf2fce7a3f9,0x97e401725e90a05f07,0x1b40207d90071]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 184 801 [0x555fb6e9fdc76c5ddb,0x1040fff8d3971eb1a7,0x88925b2fdeb6c4480b,0x580bc27d444b044a2d,0x96afd0c3770b4e1950,0xe089c16226822609ed,0x656169d386588a0089,0x448045204511557e8,0x21de09c44f044e044a,0x22596c454045304113,0x81154b61de9ec62280,0x50c9622a822991f115,0x65dc6228822616f511,0x48d445233889a0892,0x190e9d388ac5b115c1,0x8b608b45b11644e22c,0xdb117011681170d438,0x80aa7b0cb00cd47fc3,0xad219b022e96c32d2d,0x8ba06a43fe22f822f0,0x690154cfd866e08be0,0x23016f35cf2730d4cb,0xa867d86642433212,0x4640463046212a88c2,0x104cb43be033803330,0xa1df89119c11981194,0x488d408d208d008286,0x10411b011ac0ce8]) (by decide+kernel)
def stopd7_17:=stops 56 [0x37e010447b828040f7,0xf914c7f2db8fe02010,0x40f76c42e1f6175205,0xc0081be0a9205bb604,0x3e0f1204fb62010df6,0x2f72fce7e3f9004e9,0x816e0af205f8bdc7f2,0x8e4813e115204f82bc,0x880254f7205012a7d8,0x2009537c82204a9ee0,0xc817ed6b1fdad23f80,0x81437c110287b84e,0x863f9d047f205021be,0xdc81114bf479902fce,0x6f1fdada3f820a2903,0xfa00040df400881eed,0x3a38fe405f25fc6205,0x817e1f71fc807dcbf,0x5f9484817f50816f5,0x4570f70442e1ee0b32,0x2200d53dc010b86f90,0xf7200a72fc110487f0,0xd02207b822058]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 228 1120 [0x11a011942d25e11882,0xe233092708c65b11b4,0x8ce247c23216c46923,0x8b65fb3446d046a1d8,0xc011acb65fb11bc11b,0x1cc11c811c4f76e311,0x237023a823a0eeacd1,0x11c011bc11d811d0b6,0xb8d11c827fbde711d4,0x3b9eede4b11ccf7927,0xd023c823c16f25a522,0x3d8a972db24ef25223,0x11f411f094d9273922,0x1dcf6236023f16c9be,0x8fe08fc08f87b11e01,0xd16c47d04792d88e20,0xa5b623f823b023d823,0x6f245d689005bf7929,0x2331204b73487adb77,0x6c484048315b79cc48,0x483048215b6de62429,0xe241c243194fbc9b34,0x496d28ff26d8910090,0x30b624382458245024,0x1e5b12381220123412,0x24819267ada7ddb489,0xb4db124c12481244f6,0x80887b90d6931c8f75,0x92e092c092a09285b4,0xfdbb499e47784982d8,0x12641244123c1250e,0xb624916c49a11ce125,0x79f8acdffb1258124c,0x812741270126cf0c59,0x1280127c7ec5c76127,0x12881284]) (by decide+kernel)
def stopd7_18:=stops 56 [0x37c002206f8221f0f7,0x640f7044121ec08804,0x903dc1100539ee0819,0x1473ded02207b820a1,0x7b903dc110c87b8220,0x2fcf708782207b820,0x1103dc1100a09ee088,0xfd0440f7000881ae00,0xb822010d7044021ee0,0xe09b2058fe044019a7,0x2ed5102c7d860c817,0xa1205d82848163ed51,0x459027c11640b1be0,0x2c6ff0204ff02058df,0x4111ae40b0437c010,0x208821ee0fd2088f70,0x1764058a5f904410d7,0x39f205f900a7977388,0xa47f344021be41a17e,0x442fc8082f84663f88,0x522ecc102ec8442f48,0x10086f83f401037c8,0x4f88a4013e0080433c,0x40dd004041bc00466,0x480]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 282 881 [0x8cab013054adab011c,0xe3d3c9db3edfe72106,0x46589480946081407b,0x984cc23105888e094a,0xc33b386747fb129c12,0x2a8b4b12a412a011e0,0xae25585c7a56117c1,0x28812bc12b812b412b,0x5825915c4b104b00b1,0x6c096a096809661625,0xe0011c7a3923096e09,0x76097409465b12e412,0x6825f025e97f897809,0x260026025b823f823,0x8260025b8258025f8,0xfc8db5ce023825b826,0x948081207b800983c,0xd009880986008e0984,0x792637d1898c098a07,0xd8990098e093609860,0x20936679e1e49ee337,0xc3d898807940994099,0xc87942441f04cb049,0xf2c133001041270107,0xc10801274131c13140,0x6183767127410740f2,0x24f02658264026301e,0x12780f3079bad963b6,0x3013240fa4011c0048,0x4ca03ea004c2de713,0x4c233bcbd6c047041e,0x67133c13381334b79c,0x1e69ecd79390b0098,0xdda1e70268024f8204,0x8810b8b625096c4a02,0x47bd6d89a008445b12,0x812ac56dfaa89a2096,0x77879e3c5d6c75b134,0xb761ed89a609660860,0x9686a1e81e97eec3d,0x96a5bf75e1e88689a8,0x5812d8b7687a409aa0,0x4d92d89b009ae5b13,0x809a6643d304d204d1,0xd44da2d896e09aa09a,0x4412e013741370136c,0x69025c8ef75b0f5013,0x41368777921ed6eb62,0xee75b134c12e8ef0f5,0x4bb1dc61eb0]) (by decide+kernel)
def stopd7_19:=stops 56 [0x37c010886e802110df,0x148df300081b660010,0x204132fc010a46d802,0x8e902fdae23f904c7f,0xd97e2ff1fc23a40b70,0x37d6102fc3363f900c,0x9f17f90086f9006684,0x84f900cd8437c5fe10,0x9d2c7f584021be19b0,0xa40b7221902fce9a3f,0x8cb76ba8fed731fc2c,0xa46109f0052327c114,0x98cb72608fe74f1fc,0xfc4c6109f0026327c1,0xd023dcbf47a8f68f51,0xd785f83b7417ed7717,0xd6bd97e0ed6bc97e0e,0xe0ed385f83b5717e0e,0xe0ed3a897e0ed04897,0x4cbf20a8fe41507697,0xbf0769304bf0769d,0x68254bf6c0ed2fc1db,0x400ed2fc1da50bf07]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 221 407 [0xa87ae125d87b6ec3db,0x26f09456d226a025e1,0x4df135e1ec16c39f7c,0x27016c4de04d504bd0,0x388b626f026d842708,0x1ec826e051378138c1,0xd62d962728272025f0,0x26b8589cc09c8176c4,0xd008687b139c12fcb6,0x960086809d409d209,0x4d83d89ce09b2099a,0x277027699c4ec04eb,0x381300cc7b62778277,0x13b813c413c013b813,0x4713d013cc13c81364,0xea09e009de099e0982,0xec2d97e89d65b2fd89,0xfa189da3b83385b8c4,0x25854b2a09c021852,0x4f63d0f5480a8205c5,0xa939cffe627b89363c,0x7d8913e85627c827c1,0xf7354937c02a827e02,0x7e713f0cc4f604fb04,0x9f9d542e7726c7da6c,0x9fe09fc09fa1794a7,0xa0218281058a020a00,0x7d450423fa8a06165e,0x100a0e17a8a0c0a0a0,0x506c7fa2848284898a,0x34f450c050b32ae628,0x287858a1c7a9143814,0x602888948a147a2880,0x13efb5f48a242628]) (by decide+kernel)
def stopd7_20:=stops 56 [0xfdafa0ed2fc1db70bf,0x4bf000ed27c1dad7f2,0x8427c1da10bf07e83b,0xc5fe2ac5f1d547f076,0x68ac7b834eb17e0efa,0xf827958f7180d62f81,0x36b17cd811fc03cac6,0xe0175637c12eac7b84,0x1ac5f16ec7f5d5821b,0xe093ac4f821eb16e0c,0x86f80ac70df0558e1e,0x8ceeb17cd831feb1c0,0x27b835eb17e1e9ac5f,0xd0ac5f1d5c7f055812,0x8f76d02b1f60b9ac5e,0xdab5c3ecb7a3f82815,0x37c15358b76c0ab1ee,0x2749f6d5821bed8056,0x4f82beb16e7591feb0,0x53dca5604a9f6115ac,0x8a563ddb0a3f82ac09,0xf94ac10df0052b1be0,0x3ad8fe801563ddb0e3]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 203 1299 [0xd279aaaffd40473321,0xf3e65f87f501307ff9,0x6234cb6a1a52459b29,0x945ad248cb1b649097,0x3b03fc1a2c43f61454,0x59a63434e6db820005,0x34ef58c1010a8b8c85,0xe2696081815ac60810,0x34b4e43ad580b41b94,0x20547d68b246d94e39,0xc05c358ca92adbd00c,0x7ca701c8d468eb2d4e,0x104133072148cde468,0x497a904140a2a4a2c8,0x1d125247db54e47dad,0xb2489bed2345458082,0xec28eb291a4a12f26f,0xad94ab6ca5245495b3,0x6be5f690a4c69e9324,0x213ca73b73e0b5b5fb,0x246d94a401]) (by decide+kernel)
def stopd7_21:=stops 56 [0xd62fca4358bfa958b7,0xd89045b82ad70f7059,0x2053d63dc1032eb1ee,0xda0558f704143ac7b8,0xb82c958f704147ac7b,0xe0ab02fcf708782ac7,0xee0fd0558f7000ab1a,0x163f82ac10d7055821,0x84f8e947f08ed62ddb,0x5028fc7c1851f83a50,0x3028c51fc0f3145f06,0x83070451fc1990a3f8,0xfc1eb145f060ad8a3f,0x8fe140852f830a0429,0x30a3f830c147f1e0c2,0x830a3b83035451fc80,0x18d0c28fe341851fc0,0x5f06bc28fe0c2be1fc,0x4265fb210997e1821a,0x6f8bd041842677856c,0x81465ebe0c0a33f41e,0x8bd7cc8bd7c1991faf,0x825ebe0c1c13f4402f,0x182b67ebe04197af83,0x7c3052f5f056cbd7c]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 212 1299 [0xe78a780a762453a0ad,0x29e829c829d028a96,0xa80176e29f829f029d,0x2f02a0858086020c0,0x8a880a861602082a10,0xc54605450d319636c9,0xc5661b5011c151c4d7,0x2a482a419f3a6ff041,0x280420565db50130ce,0x153415301520152c15,0x8aa00a9e0a9c0a9267,0xa02a9968aa40aa2175,0x6bacbd59454e35d62a,0xa6bac54f35d6df8094,0x155cd75f7e2ab168aa,0xa05593bfbf15441560,0x982ae82ae02ad9ac55,0x154815401578c962a,0xd82ac82ab0af59e155,0x2b002ad02af82ae82a,0xb2068ac60ac40ac25a,0xb21e813e1ff6e03082,0xb3002c82b296e03082,0x915fa2a702b402b382,0x59056c056b056a056,0x56f056e054e056d0,0x580c20ae40ae247c57,0x15d815d415d02c5731,0x878f8af02b15b015dc,0x2c82bd82bd02bc85,0x57f057e0b15f40e2be,0x2c011f0164569c54f0,0xb040a9e47c3962c08,0x61816140e58b080b06,0xeacff16241620161c1,0x401641630162c16280,0x6400164163c1638163,0x16441]) (by decide+kernel)
def stopd7_22:=stops 56 [0x3f5f06187e9e7c18fd,0xc18ed04f831faf8314,0xf83223f5f062c76827,0x7ebe0d78fd34f831fa,0x821ba01f0637403e0c,0x8bd7c30bd3cf8bd7c1,0x8bd04f8bd7c50bd6cf,0xf5f222f5f162f414af,0x7403e2f5f5e2f4d3e2,0x7c0cd2f5f0427403e2,0xbf185862fca4a18bf,0x83283bc2b6a0bf64a,0x3e43283f4a4a1941fa,0xb0ca0fd26486507ea,0xec3283f49961941fa3,0x532a0bd0c299507ea3,0xa194028cfd079a82f4,0x41fa447505ea805197,0x4402a0bd64a0bd0cc9,0x7aa03825e86501c13f,0xbd0c15b507e820d41,0x214fd0f5a82f42b6a,0x305505ea804297a194,0x1021941fa]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 283 1426 [0x18bd252c42ac0590bd,0x276571f2c061095fac,0x8b19a300c217298643,0xb18b4a7a29aca5602c,0xead391d62e3f9402c8,0xe2ac3918642c4ac39f,0xb809960e7f9a601644,0x6d7508bb40ca599300,0x62202c9948d96300e4,0x14202c82231900b214,0xbe8a3311623b4402c9,0x444380b246b555b449,0x593a88396421c0590,0x334d1f0e5880b247c4,0x906230728c394641c6,0x6d1b28617774518805,0x8cb1b6138c75913462,0x6402c995198677b441,0xe96b1f569cb57e9867,0x842d380c22b8ffbe97,0x174ff017013fd5a701,0x272e6c55603e05ef56,0x6c49c9d34aaca6bbe9,0xc2165615603b849cbc,0xeb2344ff01dc257e80,0x1f20184f4c4007847f,0x3c0184340773bb2757,0xfc844ff0184f44ff00,0xb27215649c7d201703,0xb3aacade0170213ff9,0x24fe8961c02e0429f9,0x34ff]) (by decide+kernel)
def stopd7_23:=stops 56 [0xd0ca02a67e9e0ca0fd,0x43f6006507e865030f,0x283f428a1941fa1941,0x40354fd0ca2e1fa803,0x820ca0ed041941fa19,0x1fa194223f43282c76,0xe1fa18d0ca0fd34194,0x6507e865178fd0ca3,0xd0ca021fa003283740,0x30b1fca4a3f865010d,0x1417e69417e09417e,0x95417aa0213e01413e,0xe9325417a8f9505e94,0x505e932d417a30b505,0xe9e505e8205417a8fb,0x1417aa0617aa02a65,0x285ea804a97ad9417b,0x17a81417a145505ea8,0xe82505ea806a97aa2e,0xa1117aa0b17a0a5505,0xf85e8635417a69417a,0x504e80505ea8bc5ea8,0]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 290 1541 [0x18b00f810abf4447d1,0xeba22acbd74959407c,0x987cc99580ee00c217,0xa22c49c0610c5e5658,0x6300c200ee1270184a,0x22619533062567fc7d,0x3cc02e0c1855a74cc4,0x6ecf5a23149d90af6,0x2e094498c310a26017,0x67568973252e658c0,0x8db3432d3286499d34,0x22a2fb6f4d9d2d4b8f,0xa69a5021c3a003c2b7,0x1e1ffa80c21a04289c,0x787f80c216680fe080,0x1f4d405c05390ba200,0x43041fa6fa53fc5d0,0x40419e8a7296a2e91a,0x9f2b6b0c8a2681063a,0xf87a4229c4d74b544,0x4d1fdd4e5280f83a68,0xc211fe6fae90a7294,0x3c3fd3ea418b37a58,0x23fc806107d13fcd10,0x3c018434077093a7,0x22b674ff21d40770ff,0xa9fee8a7744d229010,0xb811fe4681102724e5,0xe7588a5ef363fd8b00,0xbc67cc51003c5a8a24,0x309fe42b5993100b80,0x39115346591]) (by decide+kernel)
def stopd7_24:=stops 56 [0x42754042f41faa0bd,0xcbd0d40be500cd2f54,0x8a64bb0c4b72fc3171,0x320832fd90a64bf079,0x2992c77820c2993bc5,0x3cd917e0030a64df0c,0xf30c7d83cc2b65f8,0x905c317e0f30d70fb4,0xec1e700bb040f30c77,0xdc2ed003ccbb079942,0x32fdb1a3f905c7f079,0xf32fcd03ccbf040f,0xfe0798427c003cc9f0,0xfa1827e5f0609f828c,0xe43028cfd199860519,0xf8613397e1790c5e85,0x97e4470519762890c5,0x465f820c1465fb2051,0x46778c141465f856c1,0x19be1814658ef04181,0xc5f860518437c00605,0x888e77b222397e5c50,0xe86485f066490fe041,0xa199031cfd09886647,0x49de1dd0c5f8606397,0x33204]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 263 1654 [0xf4558ff24ee80e4272,0x5602e195b42eeb5575,0x4e538c95807223b496,0xe226f89ce003c01702,0x11e9569924b588a6bd,0x7a5e4f456e7143c00d,0xb78a4c8b6f71d1762f,0x76af6551e5e745bd2b,0xd249155dbad009c2bb,0x9a9273b68b7cbd4cfb,0x7271e9ea48f935e565,0xb659bec8a41e29e69b,0x3f4b5692d3beaacd31,0x404e2dc8e9abdaacc9,0x3d4af959492abf5568,0x2fa0d7034454b7803b,0x80a82b248a65e86afd,0x37772b352cef52de6f,0x65e1c5eb45faaed30c,0x6d5e837e252bb74837,0xbda496f03740d179d1,0x5df259caeded4b795d,0xb4c95975dea4b755da,0x22eb92de256258517a,0x2fb92de2d30e6ff11e,0x51f211c439583761c6,0x2701842edc0610b571,0xe749380bc7a50d593d,0xac6a3f14597a46f531,0x32aeb660f261c]) (by decide+kernel)
def stopd7_25:=stops 56 [0x8bf0adb22fc402c8b7,0xc14bf640852fc3d6c,0xf001991be199163bd9,0x5f880410a5f866410d,0x63dc4020831ce18b82,0xb393e5c30c4f8804d0,0xb63c317a181b65f063,0x7e0830e096e75f0c5f,0xbe1c104297e1eb0e09,0xf860e08437c0060e09,0x97e15b04197e3030c5,0x39c1060419de083042,0xf734181067b820c083,0xfe30304197e1810778,0x20cbf6c8820cbf1818,0x20cbf6c9820cbf3b98,0x832fc10630bf0408,0xc28a0832fc10650bf8,0x52fc10770bf400832f,0x20cb7040832fc1060d,0xcd020cbf041a22dc10,0xe2dc107f0bf340832d,0x8327c0020cbf041d,0xbe0418427c10610bf0,0xef862fc31724bd0c20,0]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 248 1697 [0x70d505b1aa81aa4b72,0x178d5a0d580d561769,0xba575f0d5c165e5777,0x6aedc95db95b1abc6f,0x792ce019022f792ceb,0x8d640d620d6027b72f,0xacc1ad01accf52be6f,0x481ad82f392ae1ad41,0x97a692ef929e1ac801,0xb9e4a3804a0bcbae6f,0xe81ae42f1ae01adc4c,0x2f4fa92f3a5fea431a,0x8d5e0d6e00a40d542b,0x37dd1ae01aec4f1f6f,0xb8e49395db8d72008e,0xc5bf247cac6ba004c0,0x1af41ac41af057ea45,0xdb80a40d7e0d7c2bb7,0xc6bc0bc6c106c00bd5,0x1482db921e1b082f2,0x1b141b102f1b041b0c,0x1b184c38fb72d7920e,0x3648afd1b201b1c573,0xc2bf7ea602905e3600,0xd9427dcfdb6dd530d8,0x98d9a178d98178d960,0xce06c7315e565e0291,0xc4c0522dcbc0520bc6,0x5206c01d2f1b401b3,0x206d106ca007a06c90,0x4008c06d30bc05206d,0xf41b581b547405206d,0x6401481b601b5cb71a,0x1b6c1b68011c1b201b,0x1b6401481b741b70b7,0x1b641b541b481b782f,0xc04c331b641b801b7c,0x78b4e47391fe027cef,0x7a5afc0df8818b1e33,0x37c6e306e206e1158d,0x30a8d567a18dca0dc8,0x7a37]) (by decide+kernel)
def stopd7_26:=stops 56 [0x4bf0c33d2ec3be18bb,0x5b3bc3d615b27c3104,0xf0df0c15b2c77820c1,0x63bc3056c21be182b7,0xc117e3670c5f87ac10,0x9f1b38fe1eb445f87a,0x618bd072862f83d600,0xc18618bf12b862dc37,0xef18282149f061862d,0x7c3160429de0830214,0xd001810a6f9a0c0853,0x7e0c31dc1863f86ec7,0xa5f829410a5f820429,0x810a4fa204297e5810,0x7ed950c5f8004293e6,0x47f041860a77862629,0xf2fc3622f899a3f9de,0x6787782d018ef0c12,0xc98be1918fe3ed1fc1,0xce089063bc16e18bf0,0xbc7b9a2418f7044831,0x8bf6cb8fe77b1fc906,0x7e18af158862bc42e1,0x20c0ad39c3]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 283 1365 [0xc0be60b180b127a9f2,0xa013c1af81ab048be,0x37503748df1ba01b9c,0x6bf06ad05f705f40a,0xbf00b1a37c6ec06eb,0x6ee06e11be3768d17,0xc1b9c1b982c6e206ef,0xc1bc016381bb42f1ba,0xb1e0dd80dd02bb71b8,0x40dca0bf20dd20dc80,0xbbc5658bf610bf40dd,0x2c6f106b70b0a1a881,0x1bc8b71b846f8de45b,0xd81bd41bd01bcc17f0,0x2fe8437b89c6ae031b,0xbe300037c0145e2ff8,0x8d800d760d60341cad,0x60105fe086fa06f92b,0x286c006fb06b000520,0xe06ee06fd06fa06fc0,0xf2572f1bdc2c6f306f,0x37d05eaedc6f42d90d,0x42b18082ae5e37a9de,0x6f815db8dec0d820d6,0x12060303fdeec6fd0,0x401a0b638009c6ff0,0x1c141c101c0c1c081c,0x201c1c1c0c1c081c18,0x4351838095c6ff0b1c,0xe140e04278c7091be3,0xf9be63818aeb1db6f8,0xc104f1f01a01c2cef6,0xe1805576fb7dd1ae01,0x7b7c708070507001d8,0x2017e8e160e120e1a7,0xe059106fe158c080b,0xfe0c7101a0e0c70f07,0xc1c480d2d070e22259,0x7120bc7110b1c401c3,0x8a838a03898afb6eac,0xbd3c79deebc8e2c7a3,0x457e947180717000f1,0xac7170b1c581c4c1c6,0x8e281638c838d038c0,0x37ae5feba38a838d8e,0x1d3d29bdb2ff431c70,0xb71c742f4cbedfb0c7,0x1c78]) (by decide+kernel)
def stopd7_27:=stops 56 [0xf04b831de68302b4f7,0x62fc02e0c67805c18e,0x498627c10e18bf0a68,0xde0831c3bc1ce189f0,0xc77800c70cf0018e1,0xfcefe3f9df47f0419d,0x8fe0830244ef0bd862,0x7e4cf1fc3133cbf6cc,0x8ef040810c77860cc9,0x2fc0020431be0810c5,0xf47de3f88f47f0c23d,0x18a1f67a0063ed8062,0xcf06b87da03c18fb3c,0x8f73c0831ce781063d,0x7fa0c57fa0c5f9e341,0x10df007831be183a25,0xf0c33f2fdb363f9e0c,0xfc317e6790c578cfc7,0xf8c1c313e23f0c5788,0x37c3140a99f63410c4,0x4192fdb3a3f800c153,0xc5f86c85f90647f0c,0x830c3dc1061877d8]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 242 1820 [0x16e38f8eeddb8e2dd2,0x158658e447a3908390,0xd8e4827d83808b0723,0x928dfb7575fef407d1,0xe460e4416392839203,0x7290728072707261d8,0x8569c38639586c72a0,0xb43f66abb531cac1ca,0x997bfe98e5a16d1cb0,0xd1e397039683960aca,0x1cc0d73e39788b7315,0xe660e645b2ff431cc4,0x9b039a839a0a97fa18,0x7380bfb65fe8639b83,0xf0387873b073a07390,0x43d1cf81cf4f574e1c,0x7410740073f0738073,0xc839a8e8e860e8437c,0xc7072e7c3a283a2039,0xe8e0e8c0e7a0e78383,0xacbd15e623b3ee0f0,0xa503a4839d03a40033,0xe8e960e880e7e3fe3,0x6ff2e5c3a0039d839b,0xe9a0e98381c39705e,0x1a44d14e61fb3ee07,0xa283a08aa65e4b1d38,0x39f16e39906f72e3c3,0x47158e663a3a603a30,0x4f0a89f2bb4bc74d07,0x7511be52f1d402f0c7,0xbc88f147520bd12eb4,0x2f373910e28ea6179b,0x37c755075007540adf,0xd58eac7a91d5028ea2,0x91e180a8250fe61ba3,0xb02e1c41f00a87a3ab,0xeac4780a81b7cb7f0e,0xc8dff1b5cb7717a558,0x3ad03a]) (by decide+kernel)
def stopd7_28:=stops 56 [0x3dc30c2c77820c30e7,0x978f7341861ee18622,0x1860437c006186f861,0x1de181c65f8605c97a,0xc6fc00c58ef05003,0x6c1ae1f681b063ec04,0x1de0a90c5fb60418ef,0x10c4fb60018cf6c003,0xe2b30c5b8604e93e0f,0x313e0af0c5b82bc317,0x604a9de2390c4f8454,0x820c50ef068862fc10,0x1de0031437c3142c77,0x4086f800c50cf0018a,0xdb3e3f86280cd3bc31,0x56a5fa3f47f0c8fd2f,0x41450c778622297e18,0x8626397e1450c58ef0,0x831deda11fc98e3f,0xfd01a0c6fa00c58ef4,0xc5fa00018df0b4862,0x47f0c3092fdb463fc6,0x6f50317e2970c5b8c2,0x15031]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 224 1883 [0x379c4e7fb88bdff569,0x6935afe56ffa5ff215,0xd7f3d241731dcd24ee,0x1dad69d8a579b5239c,0x7271648df255fb24f4,0xc16dce4e24ac145e34,0xf2937cbdb738f95809,0xe4a25659ada70b67cd,0x4e6db8e804e06dc9b4,0xf51c91f2d37fa9ef52,0xf2b49690f17a45c949,0x47fbe93d3f241df5d3,0x8b17974dc8ff127a6e,0xd9e2c55a656df82868,0xc371d693166e3868bc,0x576809c2b2b6fd6809,0x42b0736fcec710d176,0x9c3b6809c09f66ac,0x93b9b7ed20c3dd5769,0xcb968e6f90517b7cb6,0x7f1a974c94860a5893,0xc96737caee49ae5925,0x6f851ddc95f16649df,0xf3e0c8a7972d1caed2,0xdc45e9772d5c51ed38,0x42f18b1eedb93dbf25,0x860b124930e5b78a]) (by decide+kernel)
def stopd7_29:=stops 56 [0x8af059862fca4218af,0x5ae1de0835c3bc1661,0x4181aa77800d70df0c,0x41921fc181aa58ef0,0x1de0a50418e7b418bf,0x20c6f820c58e70418b,0x8319e001063bc00,0xf041821be0fd0418ef,0xd3bc1060867820c10e,0x863bc1064877020c0c,0x18ef041814e7782065,0x51cefb40831de08286,0xee18ef041b21de0830,0xbf3bc21e0831de081,0x418ef041828277820c,0xc1d32fc106f8779a0,0x8bf0c3a727c2ce189f,0x7c14218bb5418bb541,0xc58efe0189f045862,0xe18b043bc0062c6780,0x63bdb4a58af0c58219,0xc58ef5418b1d6a831,0x3163bc14218b1d60a1,0xc58ef045862c67822c,0x683163bf8062c67f00,0]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 245 1927 [0x972eb4bb651b1f7c52,0xf544618a291b4463fb,0x64acada9a2f28ad345,0x12f79d1e6fc8fde29a,0x9588db14a22ff5d4e1,0x47145e773ae8b13cb,0x471dbe0130c9e7cac,0x7d922f212cb6e23f8,0xcac04712c373bdd7fc,0x18cd65a3b7d10f5127,0x9e5e011c0130100482,0xf2c7b27f72b0130543,0xd07f645be20260df22,0xf008e4f6c4c6995b25,0x1c7b7325d07f137ef4,0xe3ad39b13119c4871d,0xd318532edc894e2d06,0xa2c3498bf25f4193c8,0x32c4225e664e1b124b,0xe50debf1c2d444588b,0x63e6fd72f4ed5939f7,0xb891366bb7a57db8bd,0x6cf3d3fc7bdb563e7d,0x193f972c9c28993b58,0x58b9f7e4edf8f2c7ca,0xd2669acdffc381bd2d,0x549436e6cf163cfb70,0x86dc8b4e4bf1c40238,0xd12e62b602602df33b,0x125a31d1d262b999b0,0x214cd868e828a829a3,4]) (by decide+kernel)
def stopd7_30:=stops 56 [0x17e0b10c5e862df0ef,0x10437c006446f852c3,0x1fc3070cbf3c18fe19,0x97738317738317e1c3,0xd06086f86685f860a7,0x4e3f8d0c7f0c3432fc,0x1270c5f863400637db,0x97e191fe57849c315e,0x1be1be2030c5f863b5,0x8fe1843a5fb6a47f00,0x33b862bc42a18bf10e,0xbc10dfc018afc018bf,0xc5d980c5f86885e86,0x86f86845f86a45d98,0x1841bc0030433c006,0x7c006886ec80018dd0,0x48df300031b6600063,0x400637c006a46d800d,0x8e862fc006846f842,0x1be0e50c10de5818bf,0x317eb030437c2e6182,0xc0d397e1650c5f8aec,0x1b034e4fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 365 1481 [0xb9004713e93a5fea43,0xac6ba004c065c0adc6,0x1ab8f9a0f6e7a32e84,0x381b0c1ad818685cdb,0xc7a18fa00f9e6a9f1f,0x26c601a0ae37d8a8d6,0x5b27d1f446f8f940f6,0xfe197c186c25adea7f,0x7b836300e8246cf1f,0x980187028fa437c7cb,0x7c7cc07b906d01fee1,0xda20cc210f9a00d03,0x1f4419881bd46f8e18,0x30e83e98df1f481b48,0x178fac17863ea83ea0,0xa60cc80f440fac0cc6,0xeb830f1b187a23630f,0x30f83ec058f4417963,0xc8372033303ec03328,0xadab8fb437eb97fa3e,0xf1f6c1b102f18805cd,0x8817fa18fba0fb86a9,0xf47de1bfad806b2b8d,0x3ed036a05e333845e9,0x45cc9fd6c3d38dfd6c,0xc1f7c01ac1b142f188,0x83ef03d38df1d7c1c6,0xbfdde8636a833403d3,0xb1bdafc8f167a3cc8a,0xae3fbc334831102e80,0xf1ef41e68af013c48d,0x6230a3c583f003ec8d,0xf81e6c1b607f3866a0,0xe0386833582e88df1e,0x3728336037b03f083c,0xcda0c48647e207e032,0xfb7c7e11be36c8fdf0,0xc4c0ba40756c0501d,0xe07041a4448ce00c5a,0x7680726071f06db1f9,0x507c0079d07e307710,0x2e0edf8e0708b78c6e,0x202e0ec79e07721be0,0x3cf83b98df7df81c31,0xc82b07101a4819c436,0x4b0142578ee80ed20f,0x3390317031382ea01d,0x81f944d76f8db83edc,0xc1c9c1c80af013c1f9,0xf901f801f041e801f9,0x81fa41df41fa01da41,0x200e28349851dc01fa,0x3f603f583ba83b503f,0x76a1be3f203f703f68,0x3062805d5143147ef0,0x1ca01c841b747d7867,0x5819d017581f081e84,0x19d4175c1e881e8c1f,0x841e901f9c1f8c1c34,0xde1be33b8acb19d81f,0x7f107e207a507f006,0x7807c407a6062906f6,0x7a707a807de06df06,0x19c7d1067907e207f1,0x760f47a91be3f90370,0x1180be46acb19e81]) (by decide+kernel)
def stopd7_31:=stops 56 [0xfee81a727fa069cbf,0x1fc1069c51de1a714e,0xfc1069cbf6d68fedab,0xa727c0069cbf341a72,0x981132fc34e109f001,0xc9fe81132ff6044c9f,0x147d844c5383fba044,0x98a3bc5ce28bf3c113,0x44de176113d05d8208,0xe1130a9976782265d8,0x82265f8b9c7f6d78f,0x93e002265f9a08997e,0x14597e113084f80089,0xf8d84517bd05164fcc,0x3bcf0a2c51f63e9145,0xc93fb04b25f821458a,0x228bd12c8a707f6c12,0x15145f896460a3dcba,0x2617fb2613fb2617e7,0x8bf9829c1fdd2613fd,0x3051ee7a60a3dc5722,0xc4bf98f0bf99a0bf98,0x79848bf98db32fe636,0x9848b]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 232 2035 [0xb6e3fdbc6545194bd2,0x194bd2a2fbac7a9719,0x9c15b9da5ec600785,0x97a4c96844a40271e8,0x83808342acd25a9d67,0xbd8fd4d2b4281ba0b0,0xbeed4cb39957fef94c,0x36957a41e02a06c7e4,0x1d114804e3dcab73f7,0x21f73e4584146769d1,0xf0292936a49d9b082c,0x3a4fa4108095ea4820,0x7ca8211020c0b496b9,0x17cd406413e4e850d6,0xdcf953edff78e4b310,0x908483a7ff3e14ad29,0xa809867c93e10999fa,0x90960238226e9fc8e7,0x42229d88752011c2cf,0x9e7d0b7bde9f6ffeb2,0x89b67da8a320668cf5,0x17a967c84b7fc21416,0xa979296b19165eb19]) (by decide+kernel)
def stopd7_32:=stops 56 [0x9d2fe62e2fe602b4b7,0x985d52fe60244bf981,0xeb97e2b91fc57330bf,0xcc04097f305ce5fcc2,0xcc185bcc185f9e985b,0x28a5fcc285fcc805f,0x6a97f32e17e82617f3,0x9e46617f30f1e5fcc0,0x85fcc3ca97f30f265f,0x84f80985fccf85f9a9,0x84fcc084fcc085f809,0xb010a3bf60a706f6ce,0x5fecbc28dfd86851bf,0xa37f60a0429bc14914,0x428cfd83051bfb0f0,0x83628dfd8149146fec,0xd13fb1117fb0117fb0,0x9f0a48ffb2f13fb0,0x27f602b49fd8489fd8,0x27f60c27f61e27f62e,0x27f62227f60227f614,0xd8149]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 282 2100 [0xd0ab6f44bd43c6ac65,0xf4b2ae646c7e73e5e8,0xffb922c86bdb44739f,0x55167f50198cf9ba6f,0xd5ffcffa2ada22ff95,0x8282c559afa7ff39f,0xf38ab7d9a24c51f9f2,0x897559967c5315e967,0xc59096144f58289930,0x9330ea4023839f2176,0xaf9fcc510898634d6d,0x46d9ea02619da119a2,0xef54405f0453f9ca16,0x67cb19e1a01304a15a,0x3e29fb6c58d7127ef3,0xeaef6a26a27ac0d999,0x218f554b38d805f331,0x40261920854ccdb1b3,0x692b57a085826c02f8,0x4d1136d0dbd93fb984,0xe75f45a5805f35b1d1,0xb29f2c927c93eee453,0x327c969e805f0405f0,0x2f84a9d66a8805f052,0x90e73572402f839c60,0xd2567a80985a02f99,0x64325195214f80be,0x4b5a80c816732d405f,0x62a6a017c2cd94f8aa,18]) (by decide+kernel)
def stopd7_33:=stops 56 [0x517cdb51ff6106c9f,0xfc50d14bde829c1bc2,0xab2ec2be28bb0af8a2,0xa021477a0e828df143,0xe18de828df141e12ff,0x46ef41028dee82be1b,0x1bfd050d14dd202f41,0x4146ff41828dfe8785,0xd59b615fe828db0aff,0xd051bfd010a33fa0a1,0x4d04ff4141e137cba7,0x45c4ff4244ff4784ff,0x13fd0613fd01024ff,0xc1fdd0113fd0a13fd2,0xc5383f843e28be1029,0x14e0ee0628a707f134,0x5383b81ba29c1fc527,0x429c1fc0dd145f0374,0x5c29c1fc0ad14e0fe2,0x3f860a707f1e14e0fe,0x4e0ee0429c1fc50538,0x885383f8b0a7077021,0x6f0af8e0de3429c1bc,0x328fe2823837800a70,2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 355 2188 [0xddf95489c005f0b29f,0xb846f216dec49f133,0xbfbf228c4f914477e1,0x513e0090ac20008a43,0xa713e81b73148a608a,0xbed085c0860013cf48,0x89f3ed5fa76b2beb7e,0x6da455045484540027,0x5610c89af22acd8d,0x45280238451059e608,0x8ac33e455845484538,0xa62622b022983adad8,0x7076ff791541146115,0x15c2164fea64925c4c,0xd6e45804579df84361,0xb1916227c21c34b123,0x248711642064fe8654,0xb508b423d48b333999,0x922d80874cac477248,0x8436043c009e5791fc,0xc9fc8ca92fc1dbf5f6,0x5c845c00278922dc3e,0xc6ca95bf5f6da45d04,0xbfc0473245d89f01bc,0x915e043e008e1e6b69,0x845b045a045904589a,0xc2c45e845e045d845c,0x622b422f0c4d9017c,0xec8bd08ba08b00eb6,0xfca45f8ecdea93645f,0x1806a02a96aff1aa55,0xd84163b2304015449,0xf7c8c00a02716a48c2,0x118011865ffa808e67,0x4811bddfabaf949182,0x118e118c118a118811,0x809a77919411921190,0xfabaf6fbc8cb004d2b,0x19a1188119877dbafd,0x6884681df919e119c1,0x9de46a04699de46904,0x605fc8d708d613e46a,0x2370236c2368236423,0x8c43be46f046e89fef,0xef4fdbccf88df08cd0,0xc5333e228823842380,0x5286dbbed975c20108,0x46e846d046b046984,0xfde472847204718471,0x8232c232408082318a,0xa06fc8e708e61bf00e,0x80c231cccb93e9f23,0x474846715f32e01a8,0x9046f046d846b846a,0x845184730472047500,0x8e508ec13e4758467,0x2b08102320efefc8e7,0x23b4237c23604f8024,0x4771df91a047ef2380,0x23bcbac11004708]) (by decide+kernel)
def stopd7_34:=stops 56 [0xa3bc25e28bfc428be,0xf17647f04f051de0b4,0x90a39c1121477a6145,0x92bc28f7344851ee08,0xa28e70df8a2bdb6e3f,0xa3bcd02b451ee0815,0x5c28cf00b851de097,0xc1067451de41f145f0,0x1227785ec517e79f1f,0xe1ab145f36e47f0428,0x7f19a8a2fc1020451d,0xcf40147db0145e8cd4,0xfb407851f678a0a3e,0x10a39cf02147b9e157,0xaff428bf3c6851ee78,0xa086f803c28dff428,0x45790cc517cdbb1fcf,0x41144f8c1c513e23f1,0xa2fc80e3f901c517e3,0xee0860a3bec0a2ff20,0x1477821828e7043051,0x43051ee3110a3dc616,0xc146f8cbc28f73]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 285 2049 [0x2f12478045f0416892,0x48ef08f10221083008,0xd48f133e111047805e,0x5f286479046905088c,0xde4498007841984190,0x23c823d023cc5645f8,0xa47a047a9a91e6179,0xee11a811ec3a5e48d3,0xd50bed5cf948f81391,0x6b847c846b1196de48,0x8fb2323e8291b0464,0xe191fa0723f02c8fc,0x7f042005b53c91fa27,0xcfbfe112047f05a64,0x89401a401a422cc21f,0xbd240023fcb79ff750,0xaa9128108267c0420,0x9206120467c90108d9,0x218992086b921084c7,0x440906090535cfcf24,0xf9210120e120226bc8,0xd2114242c242824244,0xe54895336cb9121816,0x38243424142410d6a8,0xd336c8100e8bea8e24,0x8da0226006608b4087,0xfe4880487848119fd4,0xb612226769218120e3,0x3f112c479210120611,0xe3d97d4fc489848915,0x8dc0227006908b5087,0x311ea47f9921184964,0x484733b64890486848,0xb73e48984871a92006,0x3f9ee7edcfdb9b73e5,0x847869015008a4d524,0x504601980a8122800a,0x422b1244b91e48a811,0x460844c1ef3e11609d,0xe4922e122c54fc1168,0x9cf916c11007b7fea7,0xc848c046e811701141,0x113265ff08bc7fd248,0x3611bc046212340460,0x542120248464123812,0x245808cc24]) (by decide+kernel)
def stopd7_35:=stops 56 [0x17e0b9145e8c1410df,0xa0a3bc1401477838c5,0x802828cf005051de08,0xa28bf1d68a2f9b7a3f,0x8b145f820a28a3bc56,0x477a00428ef2c58fe5,0xa4517e80d0a37d0161,0x1fe30a2fd000146f85,0x297145b89c4517c7a1,0xcc515f50516f50517e,0xf1a38a2f810ab87782,0xc1aa5851de081aa28e,0x428efb428bf16c822f,0x85043bc0021467800,0xe2d90428ef0428219e,0xef040cb14778b64115,0xbc1050c51de0814e28,0x3bc1051c51df6810a3,0xa3bc103dc51de0b20a,0x8ef042817e77843c10,0xf0ef340851de082822,0x857c3bcd1614778215,0x7e14b145f82c4517a5,0x838a2f83b23f876451,0]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 303 2324 [0xc08d032fb3e6590154,0x91d0235293195c9245,0x2d248f011b064f47a4,0x48f19f247408dc0830,0x2393e82382d06e820c,0x3a095809c5ad5804e0,0x692427d14920091f02,0xb248c327b324882e7,0xc08ec4d7924667c922,0x242b5e1829627507f,0x47a27a82010b08f048,0x3023e124920984040,0xbd3e492811f894f682,0x48226bc20415848026,0x9260b9463f5ba83fe0,0x90831bad31f939fb4,0x8125226d24a0249cba,0x1221692545d0486008,0x4e1256124c16493954,0x609f9a091424a0cf92,0x5c125a164970496849,0x92605bc964979dbf12,0xb237893133f49b32fe,0x24d024cc24c86adcd8,0x8b69bfc0473249a99f,0x83524dc0918011c24d,0x3a0a28289310939093,0x93d0012093c093b09,0xc026049f99fef7893e,0x4c0941324a009f6a,0x92601288128627c942,0x25bb3dcf1456a1238a,0x28c65135bf65928a5b,0x92025202fdc64a3859,0x82f39f28a247825240,0x4d0894c094b339f252,0x94f0b25389a0924b49,0x9a84a904a884a80dd8,0xaa04a985b6624fcb64,0x2ae12ac35625542f24,0x4ad0cd895909581a31,0xfb1657f19dcf95935a,0xbae4fa09c12519a7dc,0xa515aa0646c0340c1b,0xf09580954154f92487,0x8777c9f256c417805,0xf049612b814dc62708,0x78256425542574afdd,37]) (by decide+kernel)
def stopd7_36:=stops 56 [0x9e28bb9c28bb9c28bf,0x17e6850437da0a2fc2,0x3400a37c9a23f93445,0xf849c515e127145f86,0xf86f880c517e79d145,0xf0ea47f1d48a2fc00a,0x145f8854517e241145,0x2f6f0a086fe01457e0,0x2ecc0a2ecc0a2fe20a,0xe0050433e10a2fe90a,0xa374008146f0b6c013,0x28df011051bb2000,0xe0290a36cc00146d98,0x7e0210a37c2120051b,0x10a6f08ac213eb051,0x2821be1731410df141,0x12fcf563fb6fc7f58,0xfedc11fdb14a4bb049,0x94962fc114a4bf3d68,0x67b2fcbbe3fb70c7f2,0x2074a63f8cf658bf04,0xe0cb07497e0e94c5f1,0x10b07497]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 305 588 [0xf5be2b00344ebf27d,0x3e445043a89215c102,0x6825581580257c7639,0x95c95708582d258025,0xad15d3e47502af8445,0x427c960095e324ad82,0x258420a82584cf905,0x2b4158424f0158424f,0x5184760475849e19f2,0x87856213e40d04b104,0x23dc4f90342b9ff757,0x43b02b109f258c246c,0x19f2594ae2b1044b20,0x882230ae3449cfa4b3,0xc6128427de3e158c15,0x384f1f27c8772d978a,0x5c942091c33e47c04b,0xb2149420966324b19,0x8804f3d24c84f91201,0x6e9216857d6fd7dae5,0x9330968004f13e4488,0x5c0934085b2db49620,0xc969093508ed089208,0xf92d227c85d324b515,0x4b704b684b61925ac4,0x1dbfde4b8049b04b78,0xd627c85e1240303fb0,0x23e8efd584a412e212,0x201cb724dc25c8247c,0x49c049009f094c217c,0x4927212d827c8600a,0xd09480950013caf202,0x7f703b7ebc01209212,0x124b984b689f218454,0x3a097508fb0974004f,0xc862152b7ed25d8b49,0xc612dc10c8127627eb,0x12de10ca1278127a10,0x2b92d2127c12ea12e4,0x3f097708ee08780866,0x825e4b6ec978096a09,0xc12fa12f812f64725e,0xc940324340a92fe12f,0xa084c004bc046811fb,0x184c084339921a4b64,0x4b504c004bc84a104a,0x260c260821a821a0ce,0x393081b4f90e4a209f,0xa47e9fa4c29a930864,0x9f53e930a0682f253c,0xf24c404c404c384c30,0x31413123780c437e43,1]) (by decide+kernel)
def stopd7_37:=stops 56 [0x748234bf074947cbf,0x1120749ee481d270fd,0x3a41d65fae0749c3f4,0x40e9187b821c1d25f8,0x6883a4bf05483a4bf0,0xbf04dc72fdb8a08bf0,0xbe081d258f7074829c,0x81d210df040e905f9,0xd860c1d25fb724b17e,0x3ed503a4bb540e92c7,0x4583a4b1be0a107496,0xac07493e0e92c10df0,0x63f8033e93e08cfa5f,0x5f8210f97e7971fdb9,0x43e4f9a10f93e21f2c,0xccb82fc9a659c1ee00,0xbf2f1b82fdb9ae0bf3,0xe5f8314b383dc2c6e0,0x4916e0c5245f8315b9,0xc55c5f831415a5b831,0x978418a5f8314e17e0,0xa30bf3c0c52dcbc23f,0xdb0314bf0628c2dc18,0x18a5f896c7f062942f,0x2c63f83142c65f978c,0x62822fc]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 134 2443 [0xa1d4b3a0f2a01940f2,0x59e1f1ba359e1f90f0,0xe594f5ae344ffc3d23,0x6bfa65f15b32f8d8fa,0x4f572b66993c65757f,0x7e4fd7323b301e8b66,0x4c6ecdd4fd7afdf5cc,0x9d776b8c656c845d27,0x6b908797a36f31c97b,0xd916d6be656fa6f996,0xab880d057101a04af6,0x57a9b952f431d40680,0x2234575f4558c300d0,0xb5901e8ae4]) (by decide+kernel)
def stopd7_38:=stops 56 [0xdc18a58bf0528314b7,0x8427c003149f062962,0xfedd11fca4e30bf062,0x6e922fc1ba20be3d78,0xc1bab8bf06e9794bf0,0xd2fc1ba30bf06e9c2f,0x606e97e41d1fc83a0d,0x8bf2f38fe0dd285fb,0x1ba689f06e962fc1ba,0x23c1ba109f06efc27c,0xfa6705f1e6c7f06e84,0x707b8235c17e10b705,0x449c1be491383dc112,0xfc012706f9a24e0d73,0xbf705f8ac5c17edd31,0x56b835c102b5c1ee1,0xbf086b82f9baa3f9a,0xb9c1be6973837c1d6e,0x1be087705fb75c7f00,0xbb23f8038e0df3471c,0xc1ae781383dd8382f5,0xc3a2e0bff4e0bf3c69,0x5fdc17eddb1f]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 236 2477 [0xae4da84da003d04edb,0x9b709b61d01e826bc,0xa26e826e47aaab89b8,0x726f026ec26c03a5a7,0x13761362551162edad,0x273e93781368136435,0x5f24de9eeb6f29937a,0x700efed937e137c77f,0xcb57270c270827042,0x57f2714ae4df0ec9c4,0x6fc2718ca4fbaf7bbd,0xa02789fa70f009e572,0x7efa70777c9c72bf7a,0x415c9ca09c909c815b,0x1eabd47c4e604e584e,0x9c62d93881bfd5c9cd,0x6f75b37273c27384c,0xd46ef77c72700764e8,0xc109cd2d939613922a,0x836c5f6f74dceaf6c9,0x274c27482744ef270,0x52bf7d7c9a60114275,0xf9b5c4e886589d609d,0x49d32b93a46fe4eb9b,0xb57276036789c437f7,0xfb659abe5ddfc9d40b,0xb35fad9b1c4ec96f3e,0x84e289e3b64ed06b75,0x64ed851a34e4ee04ed,0x7ae9fbed9abc4ee1ac,0x73cd7efd6376e93ba5,0x9de00000d4eb7a9067,0x4bad93bc1a7d6c9df0,0x2784b75c9e033277c3,0x9b79cfbf3b7d55cd1e,0xafb4]) (by decide+kernel)
def stopd7_39:=stops 56 [0x707b8218e0f7b0e0bf,0x431c1ae6863837c622,0x82fdbba3f8018e0df3,0x706fb634e0df054b,0x5f84fdc17cddf1fdb,0x28e0df3451c1be0d17,0xf89ec117e087365f80,0x96cbf044d72fc4f63,0x1ee91c17c092383f81,0xc1be081eee0df0459c,0x6f82941383dc102fd,0x9c1be0be3837cd027,0x37cf663f8208e0df00,0x78fe3af2c5f8294238,0x6a8b383ecb1364bf1d,0x837c14259c1f6a9c17,0x383df816706f822cb3,0x6f8e0df3459c1be88b,0xfe5823837c016706f9,0x58b82f41b6e0be1b68,0x4fb4704fa208e0df0,0x7ab1c13f09c13e2037,0xb117f88a1764b11]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 281 2530 [0x408044106e84c4e957,0x8820dc79bd87a404,0xeba76fbc0442135749,0xdad4c4fb07dbefae55,0x2d09e0aaf6e6349e70,0xe595720e4cb7747572,0x95721a562bdb655b5a,0xf85072648680c998ab,0x70020630b161c9842d,0x45b684453b69dcf983,0xe8b145ba68bbaafde5,0x63a2ab977db463ae8b,0xdaaf3eae8bf3d5b2a4,0x1a62d5588364e91ce2,0x1f82b7eeb5fbd1be5a,0xfdefb6d5c442adc960,0xef2ceffeae5de03616,0xf743fbcaea6b57f34a,0xd10e577b86ccd69ed5,0x7b677aef2ce7b00823,0xef0a4a9ccb55fbd5ce,0xfb3b6491f1d574ada2,0x77abca3abffa7b5748,0xa0f7bcdf37ad39b3c5,0x7a9f264349999b5701,0x68a3db1aca49d6dd2b,0x2e0820fac55f01e74,0xcdd925e201a07ed01b,0xd23eb6b4559532f66a,0x6722cc917605c10496,0x443b128b347248ba03,0x83ba159a21e09fb6a,0x821e841dd99c0b8438,0x5691f605c28b]) (by decide+kernel)
def stopd7_40:=stops 56 [0x8ecbe01889fc488bf,0xfb11334bec47b92fb1,0x1f88bc2588bcc47bb2,0x622f90622eb1142e81,0x8bec458be052e22f81,0x8bec578be3588bec48,0x4bec4109e01889e018,0x7c13c2fca3c2ef1033,0xbd1fc25e23b2fc03c2,0xbf1748fe12f17497e7,0x25e5f9efc7f097b784,0xe12f2c5f8209796e08,0xf16e6825e5b84bd116,0x4bc213e0025e4f84be,0x3cbd077922f4f823f8,0x7822bd003bcbb07782,0x17e0ef345f96d47f07,0xbc011e0ef005783bef,0x7497e7c51fdbc62f83,0xf38fe0d36f297e0d31,0xc1034cbf069b7a4bf6,0x1a658af040d32b]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 288 2580 [0x43a15887c087206492,0x869111d4938a443f08,0x642988789314191a5a,0x488642291101084d50,0x31089d652b34b317d1,0x1b638c81891b08a488,0x2b555b4518ab6a5cc3,0x498a492e5e92483345,0xd4d34c998b869c9354,0x4834e5ae5126234c92,0x9062cc41925269d62d,0x138c8593d590a56327,0xa92634c8d93c9b1b62,0x1dd091ca526d3d2595,0xcd24a4d2e212a892e4,0x25d6843813a9724970,0x749a5c568ed1f82561,0x91a49237221c892e1a,0xa4a504ae456a910e84,0x43aca422005474b597,0x441086bc9e863248aa,0xa5a9aaad4be7285190,0x92e28d022104220093,0xac8694ed08e5294535,0x21dafa4f56429110c7,0x552f94ea5cb548e539,0x12c05d6b6ee1d4ba4,0x925d228d8222]) (by decide+kernel)
def stopd7_41:=stops 56 [0x8bf340d32fc1a688bf,0x34c9f000d32fc1a77,0x7c0034c8f000d32bc0,0x8bf0698334af069842,0x62689f1d8962fc7620,0xa3f8ec4013edeb1fc7,0x404b41f24b4143e5bd,0x3d4112d07a8225a0fd,0x178f5344b41ea4b422,0x4b404374012d06e92d,0x2d008f3f74023ca1f2,0x34023cddd008f2c7e8,0xf6def285de809f9760,0x287d9ad050fb05a0a1,0x5021b60341436c068,0x6d0682c7da005a0fbd,0xa0bb400341b680d683,0x1fc57a08bfd090bf8d,0x2d06f8217497e2bd,0x4cbb6f88fe0b40437c,0xd97bc7f0b3e827f407,0xa01b65ff0d04faad05,0x8e3fe84410df2f68ff,15]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 239 2688 [0x42b9ad8a248a453a97,0x59000013d3b56a5354,0xfd3664f21d48444502,0x924349652494e694f4,0x9260dee9676bfa98a1,0x2622bbea64b262d4c4,0xa995d6caf54e4949d3,0xb6b624e474eb2648ff,0x6373e9664c9d4c9759,0x7a592693362d0c51e8,0xd2faafd2a66d1e864c,0xcf2cec6dbae6be59d8,0x592cf2d0c577239d9d,0xa62d2c0301a98a6e51,0xd3274b57ea649248b3,0x24e8674d5e9d2c4459,0x12d049f164a7157ba6,0x575146d4b92bc5924c,0xda9b0d6b6011c48ad6,0x3056a601304eab1b33,0x9d2c537556d99cd9e9,0x6b57d2a5f29d0c03f0,0x4e6601b074dcec02b9,0x57926929c4af5b54d9,0x365601900a228c5cd2,0x2a6cf5267]) (by decide+kernel)
def stopd7_42:=stops 56 [0xb7cc7fd0d0bf9da0bb,0x417d83417e215d05d,0x1a0de31a0bb1c98ffa,0xd020de01a041be0fb0,0xd900341ba393004f80,0x51fcc00d06d80d110d,0xadf7385e8aef4176df,0xc13e70dd049827ce1b,0x83e4e17a18f385e839,0xf41027ce1fa707665e,0xd0009f387e9a04f9c3,0x413e7021ba0013e70d,0x71fcf063cb704fb02f,0xe783165f9e07c97e0b,0xdff409f2fcf0204f9e,0x7e09f0d497a00f027c,0x4617e18f185b827ec1,0x27c61ee303165f83e,0x7c2ea5e8004f8c37c1,0xc9f0c08fed81f25782,0x47f04f84ecbd078827,0x940c595e0f92857853,0x20c797edf91fd2063f,0x63d116e0831e5b8]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 240 2630 [0x563a540853689201d0,0x7052e840340e950015,0x2a08ca52552054b054,0x41558100d63a537892,0x52e150614e014bc150,0x55784557055695d2e9,0xa4d7e54e85421de936,0x3e15e92013c4f2a780,0x2ac07654405390ad25,0x3025c1a32425b1ab57,0xab20ab12ba4a890a7,0x42853a1de6cab30a4e,0xacec25d1254f854505,0xa95402795681b29386,0x29d48d25278ed3cdd2,0x652ad42a842a2c2a18,0x53b055a092940019c3,0x294466c02795d25460,0x1a150e14ee579b096c,0xc65375ea9294849b95,0xfe5b7d63f9758ff6e6,0x7ff4b1f2adc2956c0,0x6a55c96e58c7ff4ab8,0xaec0caedd2ad829574,0xbc23f4a5f432fb1e52,0x957e6a55f192af4f4a,0xc00abf0abc0a560052,0x854c6534a50108f4a,0x5d5252b0c2b084d256,0xedcac42dca56185608,0x32e532e4ac4234dd1f,0x4d2c7c7f8cac50a595,0xe54e3e1d329699]) (by decide+kernel)
def stopd7_43:=stops 56 [0x8b73418f2dcd063cbf,0x63c9f0018f2fc31f7,0x25fb7ec7f0c78427c0,0x81f25f83e5117e081f,0x3e001f25f83e6f17e6,0x7c91e001f2578007c9,0xf906695e0f9084f800,0x3165fb7f45f2f88fe0,0xe0031657de0c597e68,0xdff1fcf963f800c591,0x93e887665f821d997e,0x2f41027c14e7e801d9,0x14bf049032fc13e0a7,0x204f9be9051fc124,0x27dc023f8204f8437c,0xc7f04faa2ec2ce09f,0x9f05897bc013e4fb8,0x1be0013e88df7028fe,0x1c7f9c09f2ec13e882,0xcbf7048fe09f685fb8,0x3f10bd04f882fb0027,0x45f97cc7f3009f2ec1,0xc43740027c41bc09f8,79]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 189 2758 [0xec394d20e4691b1fd3,0x94b54bedb943e1c4a4,0xe41cb1872c631a4a51,0x5a6a236c57656f190f,0xc9b186291d62763f87,0x7658caec4387ddc626,0xe41c72ae4b31b6f4b,0xb611366d8fb0bbc907,0x9143943943943964da,0xff294b4e3291652fd2,0x25b70e5b72db97265a,0x930c52fb2fb2db96df,0x3439f6296e8bb1a6cb,0x63ecbd9dd710e798a5,0x73abaaf2ec6943f798,0xa0660c6eb907229438,0xdd801e1657796630ca,0x194598a6]) (by decide+kernel)
def stopd7_44:=stops 56 [0x27e91b6600027cdb,0x4240027cdf005f327c,0x5fb82c7f0009f846f8,0xe0f1fdc1a3f859413e,0x93e086025f8c04a176,0xfe1cd1f839a3f80180,0xf2824a5e908c5f26d8,0x116e0824a5b8209297,0xa09296e6824a5f8495,0x4f8009297e125bc5b9,0x5385e8494213e0024a,0x2fc10ed4bf3e88fe3b,0xe111fc00ed49f1da96,0xbd2fe506f4bd2128fe,0x1bd2fcd06f4bf041,0xc7f0de8427c006f49f,0xa8fee1317d20e3ba41,0x2b2edc322fb85c7f70,0x3452b2fca5770bb405,0xdb97ee1b1fc76e70bd,0x801db93e3b7445f821,0xa5f878c117e1e3385e,0x78c14]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 182 2746 [0x2bac54aca0d9070158,0x2bb02b7caf2b542b48,0x50eecae00ad60a6cbf,0x4a570856b85758ec3e,0xb95c415b015d815d41,0x51c0aed13f698652d,0x5de15dc07fbf66c51d,0x815e615e415e215e01,0xd4af6032bd454a195e,0x6752bb82c0420af713,0x3252bbc4ea95ec15ea,0x85780acdea99b4caf8,0xbe84caf90dba9fa578,0xfa57e057d857906dd2,0x54afe0afd0a5798ecd,0x105f9b2c042c002bfc,0xc1034b03138657a058,0x10d4b030d9b4d3d432,0xc1c2c182c140fdfb2c,0x82c182c242c142c202,0x86058385f4b0b3d2c2,0x258405878587058685,0x7f5e9c7e726fbf6fff,0x1352e58489fa588169,0x84e3f9622153cda4b1,0x6dd2c542c502c4c2c4,0x3658c858c058b858b0,0x2c68]) (by decide+kernel)
def stopd7_45:=stops 56 [0x89f0f1a22fc3c658bf,0x9f0948ee1291fc3c77,0xf70e8fe2a51fc3c600,0x33f93e08cfe5f9f4c7,0xb2813c3f6514787c80,0x85eca00f0dd94f111f,0x7870f980f0e1f20c17,0xaf0e5c3e503c387c94,0x87e9a7870fd04f0e1f,0x7021ba01e1c37403c3,0x6ffa785f9e04f0f778,0x863c3dec3c2fc01e78,0xfb7940ba0031e1be0,0x3c36e03c447d8280f,0x60f5285d83c5e13e02,0xf922894787c84fde17,0xfb0451e1f613b28f0,0xa3c36c014787d9a28f,0xa004f0fb28f021b600,0x1b680d3c36d03c2c7d,0x166f0bb8cf0bb4001e,0xdb788ae1f609e5c3ec,0xc117e08faa5f807970,0x387]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 172 2843 [0xfa1349314c354726f3,0x588e969eaaae932ca2,0x52645d832365344224,0x186230c5940c6ea954,0x6a91b0cd9a8d91b751,0x4e5c6886dd4dea1593,0xd27097821a4f2a3691,0xec6bbab5172909be8a,0x5690b96b74fb4ebd24,0x116544335e8517b34f,0x69a6c2b29d9b1a8f95,0x3d5e4a45cc936b9b4b,0xa646f3237e95612fcb,0x8abcda4893579b2366,0x65365cca53a4a24c4d,0xcea365a4311]) (by decide+kernel)
def stopd7_46:=stops 56 [0xbf047d72fc13884bf,0x539fa11104f0fd789,0x4f021be0013c37c13c,0xbb0b3bc27c3a6f0bb0,0x807888dfe0f09f54f0,0x342fe73c2ede22086f,0xbec0f0bf10abc2ede,0x9f7908bf30f0bb782,0xf0de0028127c45e0,0x7820de00f041be0fb,0xb601e44376400786e8,0x786f807948db3001e1,0xb785d807908df08480,0x1fcbee3f8595e17e2b,0x840a5b8210297e7d9,0x96e205445b8814b17e,0x10293e205bc5b9a102,0xf9a04917a205084f80,0xb8945f3409a2fdc463,0xafcbf042bf2fdc4e3f,0xc00afc9f002bf2fcd0,0x62fc77208bf15f8427,0x772689f1dc9]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 179 2897 [0x97c0424c8c5a7a917,0xd1d680d90ad4bd961a,0x37ea66ca1e9fa6d32e,0x26aec6fd0f36d561b3,0x6ef92d618d8d72379b,0x9b8a366a864fe8c329,0x366cb99cc424588cb0,0x6100a70dbb024c0980,0xdbbe83455e61ae6c82,0xd4b347418dde622cc7,0xcf5758dd702508a365,0x5f91f6098002a0af9e,0x1f74926961434f4536,0xe9629b4b969b4b2f53,0x9766c8d24964b4c7d3,0xd34a8e96b2ea52b2d4,0xdb6966e6df24ee4d2d,0x3ea5db729a295bfa5e,0x125]) (by decide+kernel)
def stopd7_47:=stops 56 [0x158fe3b9004fb8a47f,0x9206ca63f0fb648bd7,0x890364f504481b27e,0xa240d93d49036511ea,0x90364dd240d9bc7a9,0x26e822fc9036421ba0,0x6c9be08bee5f93747f,0x5a3f8206c8437c0020,0xce0d927c7a60d92f5c,0x24faa06c976e2f1fc2,0x588364bd7188ffc01b,0xbb7198fe0d94410df0,0x8d47f06cb42fe70364,0xf801b25f8ef41b25eb,0xcc42f41b220be4848f,0xe4848027cc0364bb06,0xc0036621ba001b220d,0x52f9c6e3f98000d936,0xd2f82161352f816e13,0x23f826a29b2f826a08,0x8f604135247b0209a9,0x3d8d04d491fc135248,0xfe09a92bc7b1a09a92,0x78004d491bc0026a48,0x17e0b74c5f84d49043,0xa6d3]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 197 2924 [0xadd2907ac929373729,0x929a922969f5d2857b,0x696545495da48d24ba,0xcee953f44582936ba4,0xb9b9b74db9b6f6e5ea,0x549b1f753ec7d36e6d,0x2a6acaf7d4a4d2ed3a,0xd26a46aebd49aee529,0x4bb5e949b55de97655,0x396abbdd95749ba7bb,0xc349bcd57a405612ec,0x7ca195714e450edcbe,0xa4ab72cbeeeb5cabc,0x5380e6272ca04a89f5,0xa9ddaede52fab01ccd,0xbc07312893900e61d3,0xc8a04b00399e9572d5,0x3025c003c01cc1775,0x3adfe9410b]) (by decide+kernel)
def stopd7_48:=stops 56 [0x1fc926bc7b9a2498f7,0xfd21a3fa617597e90b,0x4c50bf4c30bf4c4272,0x4c88b70498b70498bf,0x989f0098bf3498bf,0x17c493109cfe4c109f,0x2d317c90f4c5f02dd3,0xf0575317c08d4c5f04,0x98fe944931f829b4c5,0x93223d81124c7b0224,0xb1a2498f6344931fc4,0x31bc009263f8926bc7,0x8fbe5f124c10de0049,0x7c985d65f242d317c9,0x5317c986465f38e531,0x2435317c987e65f1f8,0xe5f38ed317c9884e5f,0x814c5f38f5317c985b,0x9317d01317c98617c0,0xc5f26285f2604a97cd,0x7c9ae17c81317c1454,0x24c5b024c5f2606a9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 361 268 [0xfa1ab2865f7406209d,0xd57e829817007aeab1,0xc802e040c78c8e2c16,0x2961318479838b85f0,0xd01c602e0c2e080994,0xa54cbe5f2744262423,0x193a617083793a4379,0x4ea05c38de5c305c28,0x2660a5c4813205c40,0xc605c58ecb8a1bc321,0x180c413dc191000785,0x171a14beba537d5634,0xf0b8f1bcbe9f5971c,0x442479bcbe50cb9000,0xeac32e502e4c2e482e,0xe60d65cb85cb05ca8d,0xcd852e6875bf52e642,0x65cf05ce85f4e5ce05,0xe7c2a72e442e34d7a9,0xd05ca85c905c705eb2,0x8d75a701884e5d005c,0x972e6b6f2e582ab018,0x933580c4053a9caeb7,0x3105d109cba10b9d0b,0xc01882e782e5074be0,0xbeeb2e606f2e902e8,0x6f2e982974a3b74062,0x72b75d01882ea02e9c,0xae9a5d48acbad3fa4f,0xab0aadd2ea8d4d0f5f,0x5975c07acbad0bac0b,0x10a5d805d78de9fd0f,0x1768176617646b0cbb,0x976e001e176c37976a,0xee46f2ee0003cd65f2,0xd7e9778177617742b2,0xbbf0bbe1bfd6f2ef4,0x46bacbedfacbc10bc0,0x40bc31597741762178,0xe39e87acbc60bc50bc,0x1baca1eb35bcbc80a5,0x5e585e505d48e9792,0x3d65d585e705e685e6,0x1ae97587f58a5e789c,0x985f2f482f442f97a0,0x55fa5eb05ea85ea05e,0xc8697b02b2f5cf4ae9,0xd0bdc0be5ed85ed05e,0xeb6f2f780f5fae94bd,0xa0bfe94bbb0baf0be5,0x10be00bdf000f1bcbc,0x5f185975814be20be,0xf205e185df85de05d8,0xe60be5ef05ec05f285,0xbea0be90be80be70b,0xbed0bec0beb]) (by decide+kernel)
def stopd7_49:=stops 56 [0x3498be4c88b64c58be,0x989e0098be4df0be,0x42793042f81fa98be,0x5eb8fc7f4c0cd2f93,0xb7385eca05b97a0b76,0x82dc61760b70409760,0xe5d82dca1760b7805d,0xc5a63f82dee1768016,0x16e5b8205b97ee411f,0xe6816e5f82dd116e08,0xb97e0b7bc5b9a05b96,0x2dc213e0016e4f8005,0x2808fe1011f82023f8,0x40cb2f411a3f83ac7f,0xbf340cb2fc1032cbf9,0x6109f000cb27c0032c,0x629b2fc2ba10b2fc19,0x822473842c1123bc21,0x4af1ee10b3448f7085,0x917ec9f2fc9227c216,0x7a3f842c617e7f11fc,0x858354bf4010b2fd0,0x21608af]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 308 3054 [0x79001e012a17c4a1eb,0xacde6955812a17d593,0xec0600dfac85bcb1f5,0x311ae914bd01880f55,0xdab10ab6f30cdfac8c,0x1e13648c452f5d87a,0xc42e58845bddd26288,0x9c409722a68ab1c64c,0x1f696cde49c80970be,0x370595b403704d8c3,0x2c8195b3a04b1d5f44,0x1f1e5f409609bcbe53,0x21041808414b32907,0x6499150797be95d34a,0xafc797e9e7d2280840,0x21a144a42990ffee65,0xa9dd7a52c790ff188,0xcaa85dc7190263010e,0x7734f3f55f66ca99b4,0xe5caf48d8fe4991baa,0x49b1084c8021e14d8f,0x55b7f73ce52fcde6e8,0x397a5769fe4e1919e9,0xdb72c788817014d749,0x32302e02ca32808614,0x63ffa591d17d4ad404,0x36a56eba2a946523a7,0x10c2ab8c3e74a320e,0x2ec661f2721ac94a9e,0xd2ab8a55f187ce989c,0xc6b1a6bc3f26c7924b,0x49c2b5c8d008a088]) (by decide+kernel)
def stopd7_50:=stops 56 [0xc5f085fc2fc21668bf,0xe8fe3371f866e3f97e,0x4317c10e3f97f47b2f,0x857411a5f9a28f97ee,0x44811a778a6c11a5f,0xd120469ee0890234e7,0x2f4bd23f92046de3dc,0x147f0588234bd9408d,0x35c925f8235c8e5fb9,0xf8234617e08d385e82,0x97e08d06a97e8011a5,0x34b15e0811a5782046,0xf8237e17e6811a5f82,0x85f8004693e0011a5,0xe82247b8234213e08d,0xa6891be15d2488f70a,0x80246f8574d1235c2b,0xae9c2f43ea48bf0ae,0x89f0ae962fc2ba08bf,0x7d47f0ae8027c2ba6,0xf3fb8fe17b1fcbfe3f,0x6cfd0068327c11a0cb,0x92f411214d9ef2890a,0x4a2430fd2447]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 207 3134 [0x3754bf72541cad2d63,0x97b6bb5a7270c98f6d,0xff769b1e59b4d7493,0xc614359c9a5e659b43,0xf8cce011477528fdbe,0x89d2cfa3e252cbb52c,0x8086148a539715d2cf,0xe46eaa799404315baa,0xd5d7a010c8faae94a3,0x4692a3e9f4925e9b6,0x2a4d40431a9e8716,0xa51f010c4a1111c044,0xd63e755442522947c8,0xda2e77a214a372010c,0xc63f6fe45efe998c7e,0x46376fe63f0efee98d,0x8b0c7593a3459c652c,0x5a36feb418a54659cc,0xde4dd9bb1d465bd10e,0x7a8507c951641c39a4,0x8611a5c69f074ab1a7,0x5e6480]) (by decide+kernel)
def stopd7_51:=stops 56 [0x1eb281123f424248b9,0xa247eca2488f594089,0x944af1eb28d123d651,0x376500246eca0048fd,0x2387e9206097b28904,0x2488e1ea0891c3d411,0x3d4d12387a9a2470fd,0x470dd0048e1fa4af1c,0x241052fc91c086e802,0x186f822430f7b048bf,0x97ee4b1fc9502f8012,0x54922ddc9a3f92071,0xc7f2409d27c1e2489f,0x82bc916e0af245fb93,0x23f88e4913e115244f,0x48f772a8fee531fdca,0xb4922dd01a246ba004,0xe3fc6245fa00048df0,0x53dea122dea122fdca,0xfe045f92485f82240d,0x89029cfd08882247e,0x6f8225f0f7340891ee,0x890437c00224]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 262 2972 [0x637802103f808416b,0x40c730c720c7112638,0x2731bc31242cc750c7,0xc011431c0298ec008a,0x198f418f20731e031d,0xc710aac398f66a0229,0x8dc1008a18fa24c7c0,0x774c7f0c7e0c720d9,0x6408e98e6008611900,0xdba63c81d264186410,0x98e8190c190a14c841,0x64381f54c7a0c7603,0x886ebce63a86448644,0x22864586450007860,0x2302a731300fea0308,0x14c781380ca2731ec3,0x4c61358102191a00ca,0x471ac0650c8a1d4e5f,0xc00650c8f1399163a6,0x98c46a64886481ac05,0x644864905740650be,0xa192a192846649802e,0xe03919d599103ae80c,0x905e4802a008887983,0xff32582cc96358d260,0xecc4d0c3c0c130bca1,0x79c15260a05e5802a8,0x30542f3c2f38280841,0x34bd100800d2f4074d,0xbd50bd40bd30bd21d,0x5ec0ee5251fedf4bd6,0x71d325c365a1bc60b0,0x90d37e99301b4338c1,0xc990bda0da4c180bd,0x55325c37ea4c9a0c19,0x306c2f742983417b81,0x890758b2f78d4b0110,0x453531402c045320,0x965ef89cc510bd405e,0xbe00c9c15299366ae,0x62719d4be100470c3d,0x9d4be2004c1531d876,0xce6279]) (by decide+kernel)
def stopd7_52:=stops 56 [0x3dc112487b8224c8f7,0x20891ebf8116ff8112,0x2247b82240a73d422,0x103dc91ee089643ded,0x44817e7b843c1123dc,0x891ee0890504f70,0x35c112087b800448d7,0x2849176a8917608904,0x913e08b244f82245b8,0xdcb248b73448b1efc0,0xd7248821ee0092235,0x3891764820e5f92441,0x86f92685f920a7977,0xe6890435c9342dcd12,0x420bf257821af80916,0xf1fc1fe48bf2420be2,0x21be4a91766091760f,0x80246f002410cf0048,0x12106f002420df07d,0xe0ff004f83fc01237c,0x4376400246e8048893,0x48db300091be0094,0x1fc90427c012a46d98,0xe5b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 410 1039 [0x8bf38b830b2e082d4b,0x5aa62299d4b9f0b1c6,0x3264f8610864f064e8,0x5f0183e1740161c045,0x1142988c187019401,0x65189cb29944194207,0x96610864e85f206520,0x93c184017ca192c6a5,0x98328c0e5994a17cc1,0x5f41a965f3864e0532,0x329c2fa832900e5f48,0x50a94ca90c790b32a0,0x2195864a65585f5865,0x50a995c18f4195a194,0xaa325f61bf96657865,0xa8dfccb20cb10cb00c,0x771d9cca23252fb432,0x5e4bbd717de3a697dc,0x9d54a5f89d1f17e02a,0xb337f297e43b8e3e57,0x53399682a5f991fd4c,0xe10297e82b32d8d4cb,0x8bf50b8539bef6fbe2,0x26c31f0314830f8beb,0xc01a0d63f197ec15d3,0x2dcdfcc9c1531982fd,0x65c865c11f8dd2fe03,0xb2f174216f219686fe,0xbc15f2184413b05f3d,0x191c18fc16de152c18,0xf419686fee99681930,0xe365f1db27174416,0x88e187415f4184611f,0x1976197416e0152e1,0xe65906591bf991e190,0xbc65e05c315dd32c8c,0x5e9bfdefdb1f170e6e,0xe8c330032fc32f8ae6,0xb330c330833042fec2,0x8a677986215f818482,0x437f329c3240320449,0xedfcba30ba40b7b0cc,0x2e1833183314bdbb62,0xa6488641092fec331c,0x3cf4cc80df7f32a0f4,0x542bef5e2ff02e2001,0xe85dfcca90c830d74c,0x102ff833287666485f,0xcbf0f98aa65d332033,0xb30942ffc75532a8df,0x19982aecb892b99963,0xa6ff7a76c3c5c51b9f,0x50cd00ccf0cce2b999,0xcd30cd20cd10c020ba,0xe61906caff0c2612ac,0x566fe6498642062b1d,0x974a174c16fa198819,0xcd50cd42f3ed83b7f2,0xcd52601066b05c48ec,0x4866c0532503214335,0x619906fe656066c861,0xe9c76a94cda1d9b986,0x330d02c00309c300c2,0x38ba87dd995a24c572,0x3014013c335c3010ea,0x1b2ea6148580861409,0x2e2c013c2dfcafb97,0x6a07bcbb5fe30182ea,0x83370336c498b05798,0x2ba6ccae37f3254321,0xc178f180e1718741c5,0x6f1c66]) (by decide+kernel)
def stopd7_53:=stops 56 [0x47f08e922dc23a48bf,0x84fac245bac245f8b0,0x92086e9a14213e2c10,0x4821ae2c32410dd187,0x84821aeb090437c2e6,0x5245bb9747f00489f5,0x27ca138cbb3068fe16,0xfdcc23fb97c7f004e3,0x8fe007ae50df224942,0x11249f2249834bf731,0xe2fb9947f2248427c0,0xb4b77358fee691fdcc,0x5da109f002ed27c10b,0xb9bc7f38c8fee6d1fc,0xe4f9a10b96e0842e5b,0xdce23f885c213e0042,0x2263da44c7f158942b,0x17c562008f402b12fd,0xe57b9d47f3d88fee73,0x37e5f86fca15ed837,0x800df93e1bf73b97e8,0x6fc217e0037e47]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 149 3080 [0xc332432dc32cc32bc1,0x28cfbf98b23b9fd302,0x6a1960473324337433,0x316875d99be19bc19,0x62d8ee732d832c4338,0xd7753034ce66e86590,0xd99686fe62e066519d,0x19c226530382940961,0xda9c6699c419c219c4,0x96f1a7199c45a67091,0x4461341ef3e53ce670,0x4be84d604d219c604d,0x4a9363c3299c804d82,0x199ca0e3a04d004da1,0xfd294269026e126731,0xb4d8f37ca4df66f5cb,0xcfcba687fb56ee4d8f,0xb573e5ce4a13796a7d,0x13eea6fb753ccb1872,0x6738509c0494ce7]) (by decide+kernel)
def stopd7_54:=stops 56 [0x5697ce791fc37e109f,0xc1520ad2ddcf63fd00,0x696ee7d1fc15a09d27,0xf8fe11505693e0af05,0x7400815a7bba047f73,0xe16905696e80d02b4d,0x2822dea02b4b77418f,0x2b521ee09902b4f774,0x15a7bda040ad3dc10,0x7e7b843c102b4f7059,0x7b80040ad35c102b41,0x6e0815a10d7040ad08,0xc7f340ad086bb40569,0xc9ca3f847415a5bba1,0x435c9ca109f580ad2d,0x46176245385eac0568,0xbf3ff8fe245285d891,0x9149f122962fc10914,0x5f9a1c115ee891fc00,0x3aa70bd7458be68734,0xaa57820ea97ee8d1fc,0x683aa5f8754b15e083,0x13e003aa4f800ea97e,0x44117e311385e87542,12]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 135 3304 [0xfbed3f652a73955967,0x34a4934bb94dbeddaf,0xeb3f1dbd4bb72b7295,0x95798ca4928d6871e1,0xd6b14ecf15bfc65ce2,0xa74ab393aec51513b9,0xe91a49fa498fa5ee78,0x15a8d152d1b37eea75,0xf6faf246808a64bca6,0x8e33539631969d3b74,0xdb9a9c801a0d4f1a7,0xee8a7756b5b76a12b5,0]) (by decide+kernel)
def stopd7_55:=stops 56 [0x9f1889a27c62258bf,0xba3ce17a8011fc6220,0x479c3f412608f386e,0x70fd073823ce1ba0e7,0xc3f4d023ce1fa0811e,0xdd0008f386e800479,0x97e1a904797a08f381,0x30df0408f187bd8047,0xa823cbd7488fe0011e,0xeba4c7f078823c9f0b,0xf0008f286f84ec11e5,0xa0811e0a73f410e08b,0xc0020479be08f05397,0x860c11e5e820478437,0xa5ef004793ea811e5d,0xda17f3811e5d823c58,0xbd047882f8c1e3f823,0xe009f3008f2ec11f10,0x8f886e8004788378c1,0x3e91b6600023cdb000,0x47f74b8fee951fc002,0x8434617e7821a5fba6,0x45f8208697e10d285f,0xdbc5f9a08697e10d4,0x3e0021a4f8008697e1,0x43421]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 177 3329 [0xdf51a0e1ca8391a1f3,0x3e46bbedb9ae9b6e9e,0xcd2b74a4e6ba1927d6,0xc98cdd6ddd88ea4dad,0x8c549a55b52e1ea92c,0x27d7dda9e336dcdb72,0xf52f338f1460a26d69,0xae6ff1a26dae44b4e9,0x66edcdb7d6de30a24d,0xef1ae9d5aadfd39bac,0xf9b8a4bb36bd3cd136,0x93451bbd53635c3bb0,0xe02b01f26da9b76007,0x8de88b5a5fc51b24d5,0xfdf55c6ac66fea70d3,0x8ac80a3c1171fa56ea,0xcb39e1b72cdf8a38d3,0x5202321147c09c48]) (by decide+kernel)
def stopd7_56:=stops 56 [0xbd0c09c2f570304bd,0x5c70fd1ec9c2f41d67,0xc097ae9b1fc1262f9a,0x8604a176181805dca0,0xa3f8606e176803025d,0x5f820c097ee9f1fdd3,0x3024f800c097e68302,0x1fdd423f8604213e00,0x1d65fca07597a2d1,0xf83aee17e14507597f,0x445b8207596e081d65,0xebf85f9a07597e0eb,0x17e001d64f8007597e,0x9d717e0eb084f83ac2,0xf8f65117e3d9045f93,0x8aa47f1ec8027c9ce3,0xa7c9f0429f2fc1ae3f,0x7e8c947d5c3252f400,0x971fb2970c3f651e5c,0xfdd463fca5d78fd946,0x405c7dba947f5c1032,0x1bfe9717e7812e3dcf,0x797]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 171 3354 [0xcadfdb71fcb6f6e6eb,0xfea4a1963f76f9b7d8,0x3f632a76e5f65134b6,0x96ddd914adca55e915,0xc6742ae64697b1e6db,0x34f990656e551a76e5,0x6e1a74e4956f1a7cca,0x8962adc4d2b78d391b,0x76ed451ad071ad5d10,0x1f2cc310658719762e,0x710e6aa15186bf947,0x32afeae31ad428a839,0xc675191d46391d7196,0x9b6f1a76e55ac6455a,0x50d465ac65ac6e]) (by decide+kernel)
def stopd7_57:=stops 56 [0x5713e3075c4fba9c7f,0xbf7548feb820a5f8d0,0x2e186f825c30f7b0b8,0x8cf5c0e32fd7502f80,0x4e93e0f15c4f8080b,0x8bf159ae2dd00a3fae,0x2ab89f057ae2dc15eb,0x170254cf11cae27c2,0x5c6fbab47f7558fe,0xf92be32e2be32e2fd0,0x7e2975c5bbabc7f5c2,0xfab9217f51716f5171,0xf825c0a73f42220971,0x88fe0970437c0025c6,0xf5c3a727c2ceb89f75,0xa15c5daa5c5dbacc7,0x5c4f822d713e09717e,0xf00b911beb81b65ff0,0xa8feb820e5fae4410d,0x2fd7053cbb9cb8bb75,0xf75b8fe6970437d734,0x49d717e18d00b8d]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 118 3344 [0x2dc11f0a329a534db7,0x3490494d3f238cd3f,0x86928eca6cd4023350,0x6349a6a0919ae9a69e,0x3fdbc66cd41238d31a,0xe9a381a841b8cd1b12,0x3058d2536329a69b37,0x90045ba6a1892ba69,0x7fc669385ea6a21196,0x34ba694d5fcd363ceb,0x7048428e3d638caffe,0xd5fcd3c0d04882f7db,0x34e5fbbac6bf9a5015,0x8e]) (by decide+kernel)
def stopd7_58:=stops 56 [0x97e0177c37c406b8bf,0x7f02e2fdd723fae120,0xb8417cb8417ebaf043,0xba117eba9176617176,0x6f005c10cf00b821be,0x6f005c20df07d805c,0xb8dd0918027c02e1,0x66002e37c02e886ec8,0xc6f805d48db300171b,0x84f805d08df084805,0x8bf08eae2fdd763fae,0x3d704374d12109f58b,0x35c10df161ae086e8c,0xbf00b89f58b821be17,0x35cbd9417b2f42cab8,0x81227eca040913f650,0x29817b2800244dd948,0x3dcf03d4bb9478a1f7,0xf2bd17e7bf16f28f02,0x23e4fca0078df1538f,0xe5642fe50c0929fa78,0xb4048fe2431fe5582f,0x12810c3dc1ea30b]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 254 3397 [0x3e6b1afe6dbb168dd2,0x5635c812300b118301,0xaa2fd1ef2b6affbd7f,0x12419b7a474bf873ec,0xa56ee33ec5757faf34,0xbfdb9e655d5fddbb90,0x9280590c980a03576,0xf410d7276447d038f8,0xd0b239d20f3064f791,0x2ff6e42bfdbb511b5f,0xa9232a55fdda3dd227,0x5c0a10d96390f99b24,0x72017f049802cc74d,0xd21368d95477abc8fb,0xac39080938f197f295,0xdd638f58e30a6a8e34,0xc71ba959d2b78dd2fd,0x78d7f8d52afe5fbba,0x8390724e141cb50e19,0xc45520114201082d46,0x2a2ed45917a4f3cf14,0xcb253459402282a927,0xb6899b008a0fa34f45,0xa14749515549da2f62,0xac1d92a01e07a24d9b,0xc7d24e6299a7de9724,0xa564d2f729235f9394,0x84d1a2e546df0]) (by decide+kernel)
def stopd7_59:=stops 56 [0x185bfe185fca1888f7,0xf1a68c27e500186ffe,0x8a1de3711fc6047c9,0xb4b7fc50b7fc50bf94,0xd34a13f2801433ca14,0x5d820909765023e4f8,0x1bc5d9a09097612144,0x6002424d8009097612,0xa93e081ea5f8484213,0xc225d83d44865d8007,0x3d51176081ea5d83d4,0x5d83d6f176681ea5d8,0x5084d8007a936001ea,0xe55a2fe5020659fa0f,0x4778dcc7f043732f,0x8d34113f2800233e50,0x25e8208f93e0823e5f,0xc61a3fca0a597f2816,0x47c9f4411f2fff222d,0x5f8a747f14efe2fd10,0x22e5ffe48a97ff8486,0xf16e6bf16e6bf17ff9,0x3f17ffa]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 300 3454 [0x9c3c02280229e92532,0x14d4f49aafa2772aac,0xe295255d6735a4f53a,0x4cba362ca3c48d8a50,0x69cbc898e5eb40453d,0x1e3634498b9f640229,0x3c19e73ed22c9e85a5,0x8dd39453915e2cbda0,0x964914e4a2bd924c7c,0xf7790f0a517e496483,0xa35d937aaca4519e24,0x2d69b30c5995b1e1de,0x6ad1e4991b6cc79565,0xe9e4b1a3af493258d9,0xb241f3ec3e48df61f0,0x44dc555126421cb21c,0x392b1d19790fe445d9,0xbb8b4f98a68377a5c9,0x5fe49771652ee34b24,0x54efc57f9008a24a7b,0x2d119d3451263c9af4,0xcd94592a315952c916,0xccb7ac877ac87cb567,0x287595b140781a3486,0x3ff47f32f524eaa402,0xc0229eda6ca73c0229,0xd0a2a01148fe4dd56c,0xc3ba1f202289c7c3e6,0x46ad1fcdb98d00f047,0xbd2ca6c9f7ad1bd011,0xcb221c390d070e432d,0x1077404504721]) (by decide+kernel)
def stopd7_60:=stops 56 [0x3bf8b7fc109f01f89f,0xdff2454b7fc2432dc5,0x1f89701f8b7fc9172,0x8425c014b497fc1097,0xfe54e2ee50b14bd296,0x9a08f93e47b1fe5342,0x5e8ff2b017f2877a5e,0x42f65082faf047c9f7,0xb1fe5422fcc4a2ee54,0x6500106f0008f93e12,0x8db312801b72804437,0x8df084ca006fca014,0xf0958be002564fca01,0x7e11f27d2323f871c5,0x9a0c12fd23211f27dd,0xe0c12fc5260c12fc2,0xce0c12fc1260c127c1,0x7eec11fc1ce0c127c1,0x7e0c111b97e0c12c79,0xb14bf30b8fe0c17619,0x304bf0608244bd060b,0xc18250bf0608c2fcf0,0x18288bf040c12f]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 317 3522 [0xf91184d5da63750bb,0x326d574760a2dac591,0x1aaec9770d1008a670,0x1c9b648a310724d2de,0x4dcd550bb2110e49b2,0x1b57b903236cf9c8e4,0xa7f2f63311f642c4f7,0x431b20e81a3354657b,0xa30564683abdcb0766,0x390740c9e33536577a,0x55bbd5fe775c42b21c,0xc1c83aa419133968ed,0xd5fe220c899cb476aa,0x4a6ddf88322672c6eb,0x3b766307244d2192e9,0x60a01e01a2a3a0e44f,0xacb77ac5c6eb887cba,0xb0e52549325678c521,0x1f549325678d25ad32,0x7ac46ebd63e0e02b04,0xc9e6e735c62549b266,0x98c92549b2667ac59e,0xc93a6a4cc9d89233d6,0x8b1b4f0eec9233d698,0x47595a59f9a9daa9da,0xe0e4e92d3b7ac14345,0x907cacfcedb95a3aba,0xedf4ab6483e49b07c,0x407ad3ab01fc22d5a7,0x3d0cadc37407d13889,0xbf43b531b774d5444b,0xad386745ab01fc0d3a,0x9c8ff20dd14ea97e86,0x8afd0ed24abf5597a,0x1917af229184ae3e03,0x2b4e]) (by decide+kernel)
def stopd7_61:=stops 56 [0x4bf060de2fcd0304bf,0x82109f000c127c0030,0xce14d27c12614d27c1,0x65d9e0a6976ec71fc1,0xe8131fdd923f85342a,0x697e6829a5f820a697,0x534213e0029a4f800a,0x24c5265f839d2364f8,0xa615385f824c5264f8,0x49821cbf0678a4ce1f,0x73821cbf049821c9f0,0xc10e70fd073821c9f0,0xcc323f821c46e5f833,0x7185b9e04396e61b1f,0x21c28a5f821e017e08,0xe08776597e087b85f8,0x5f9a04397e08776697,0x10e4f8004397e087f8,0xe087084f821c217e00,0x67824ce1ba09307393,0x86dce17e0933470df0,0x49822fc1261b7386f,0x89f0499a27c12688bf,0x824c013e1b71fc1277,0x24c613e0933c4f]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 278 3583 [0xfaa938aedc5144acff,0x2e04aedc3201705d,0x6e4292013982260139,0x6dc9a2928226803903,0xffdd30fd8ff65f47ff,0x24d8fc97dda9967322,0xe85be95b9fb6957b99,0x5a25a228e44084e404,0xc44e27f20ed4879db9,0x2a40c5c7cdc7268649,0x444f1388942729fc75,0x2258e91a4191bcff93,0x96254ee48d1a11404e,0x24fd8f154d2d3a7561,0xa5e9655748d0fd1573,0x4e1916e92aee0a6969,0xdcc53ba9c96a288a4e,0xd22c8d2d3956748d2d,0x2293022884d844c084,0x1654c51aff1d723918,0xd51074f3442af50fd1,0x4e08a42061134cf508,0x1b729fc9d0f2ee7a8a,0x9d2d666d3fbb3fb062,0x9fdd3a58cc5a7f60ce,0x8729cb253f94fe9c32,0x3a24e4194fe4b4d49c,0xe4d57249c83f55]) (by decide+kernel)
def stopd7_62:=stops 56 [0x89f0498227c126509f,0x1d27c1261b727c1268,0x839ce1baecf1fc1268,0x383bb2ec85270bb067,0x707766d90a41ce70db,0x38c27c1ce08127c1ce,0xf0739427c1cf009f07,0x70bd2259c2f41ce089,0xecc70fd2269c2f42a2,0xfa6b31c3f730c387e9,0x9c2f503670bdcd78e1,0x88e1fa0cf0470fd189,0x37751c2d751c2f419e,0xbd0679c086e833c01c,0x670bd2979c2f424670,0x8e0244fd06b9c2f42f,0x809137401c0489ba0,0xce17e61d1fdda23f9c,0x7811c3dcf40387d840,0x4c7f0078e1bfe8e17e,0xf8d04e13e307384fbb,0xb070bf0829c2fddaa3,0x2f800c386f821870f7,0x8070cf0719c2fe81c,0]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 272 956 [0x480a5008a61ca6164d,0x3fa73948393cf75c8e,0x89f272b072a872a06f,0x4540e580df268672b,0x23999fce5b0e5a0e59,0xca7392c396439544e7,0x81c303b6f939583920,0x1c7e1a6fa1e9cba1cb,0xfa95fd38642bb5f997,0xfb0ee65c71f8ed79a6,0x9f6d29a0465fc70d06,0x7db526c3397c7672f0,0xd72392822a873004e9,0xe610b93978f6d56ff,0x380e640d370e630e62,0xd3a0e650e610d390d,0x63d386cf4e412dce62,0x734859cd01cce47ce6,0x1423386c3854d67350,0x71df4e5c0e420e1c0e,0x9439a88ce680e6b0e6,0x87370eeb39b439b001,0x246738072e87218737,0xfdb9ce61ce400ca1ce,0xd1dba7390736073313,0x9edbeb39d08ce730e6,0x4f4dfa03f4a73a0733,0x73a9e9cee1cec2739d,0xce760a6ad073a873c0,0x5b0e780e7723cfe1f8,0x99037d37eccafad4cd,0x388437ec8f39e455d3,0x2039e8d7271109357c,0x14d55393cc808a1738,0x624e090e7b35394001,0x9ec39e88f539e4c9c4,0xc7ba1a7db4db4d2a73,0x10d7133ae389037f04,0x72906bf073e1aa4e5,0x39f08ce250e0a1272f,0xe7d0b370e5f0e26125,0x8a0360c29c4e1b0424,0xe7a0b381d9b39f43]) (by decide+kernel)
def stopd7_63:=stops 56 [0x1c37ddb23fbb5c7f,0x6d8ff18e15f18e17e8,0xc2dea1c2fc52e70b77,0xfd4870bf186822fea1,0xfc10794e1fa0819670,0x491fc69270bf06d9c2,0x85dce385d841ce17e3,0x347021bed0e17e14f3,0xbf0c680386fa0847f,0x39f0df1019c2fc24e7,0xbf1209c2fd0463f80,0xf1c105fde3810dfc07,0xfd2385d98385d9c105,0x38027c01c0867c2385,0x7041be0fb0070de0e,0x76400386e803820de0,0x70db3000e1be0221c3,0x401c37c052386d9800,0x7d61c2fc042386f842,0x9ba7020a7cdd095842,0x6f85cce0437ce04298,0xb747f225942ed61c08,0x88965fb]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 282 2873 [0xaf3658c935e90cdced,0x149691b34dfa473f09,0x94e2a2d38a44da6ba7,0xe7400e80881cfe24ae,0xe530dfd23e5e4c8c23,0x1843a000184d4e600,0x71f4fac7cd440c4c23,0xecfe7099a9cae1bfc1,0x1a3aaf74fe6ff87408,0xcae7410709869a0619,0x34e013d0204380037f,0x5767f399402403918,0x79fcc8e35391c0e716,0x6741874189ddc9d040,0x27f34e0213ba74211c,0xf3539200e70115ce85,0x33bddc9d0a079fcc8,0x6743874315fbc05c0e,0xe393038b454e0b17f5,0x3a109fcd040c900883,0xdaf0224393434e043d,0x32e9c9c1c5e1c5c15,0x432483a209fdd9fce3,0x6874607458745193a2,0xbddcff6e7188706074,0x715fbc726005c0e053,0x7f3a44567480747874,0x7c74413f9c6424e0d1,0x6c39a0c1926167c10,0x264fe719870716e749,0x27f38d029d2a1d281d,0x417579c1e24e960e89,0xfce062bd79b2c659f8,0x93a5c3a289fce35155,0xe683864a839380448,0xe5a6ed3a683a643a60,0x827f0244af38d829c0,0xe370e8b0e380d08072,0x9a0e92233a3038e48c,0xe9c1d9d363a71d01ce,0xe71e0a9d3c4774e9d0,0xd561d3a6c39e03a7c8,0x383b39d08cea10ea00,0xce74e8e9c761c7a1d,0x1d38f838f]) (by decide+kernel)
def stopd7_64:=stops 56 [0x7097eedf1fc0112c9f,0x82a25f8544617e1517,0x7e151445b820a896e0,0x6f16e682a25b9a0a89,0x800a893e002a25f854,0x45f9134117e151084f,0xc89a009f40f8fe44d4,0xd98a1f6c3317aee31f,0xc6ffacc5f9e0598f73,0x7f9b217eee51fc01ec,0x1888f7059861ef6331,0xed81663bc066186fe6,0x627db00cc6782a7317,0xb3143bc27798bd078e,0xb3029cfd0198a19e0,0xcc6fdacc5fe605397a,0xb319e001663bc002,0x59819a7782cc10df0,0x6627d5662ec2cf989f,0xd0198b19e033163bf8,0x88df0a5e62fc16398b,0x6ee71ff322086f80cc,0x199a17f3b317]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 126 3746 [0x86165010cf4397d29b,0x39143ea02191f8c380,0x8a41c8613107282c1c,0x78ec1d74e0e1f0e4ec,0x850d1508d10ea1d38,0x570d070a36b970850d,0x23cd46ce93caf452fd,0xbfd7fec91742716a5a,0x5552d12d0a6ff010c1,0xdeffd73dfe21fc8cd6,0x518c68b6e36e02181e,0xeaa021851b7495fe54,0x744d8197f368daff56,0]) (by decide+kernel)
def stopd7_65:=stops 56 [0xe6105f60cc5fbba47f,0xe6845f98cc5de6885e,0xdd019841bc0d7004f,0x35236cc00cc6d80cd1,0x334237c2120331be03,0xd1fddd63f8597317e0,0x6081225f8220f97eee,0xef11fddde3fb634597,0xf51fdde63f8234597e,0x419d187b8248e97ee,0x4bf77b822fc33a90bf,0x3a5d820ce8437c13be,0x79e047b833d817aa83,0x1fc19fe8bf3da8b706,0x7885a5f848cf17e827,0x2b1fc62a3f833ec17e,0x3c6223dc19e0861ee8,0x186fea185bea185f83,0x42d2fc24630bf06780,0x76da8bf06782a4bf18,0xefb1fdb0efcb76da8b,0xcf06897e0cf09d97a,0x2748fe]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 193 3748 [0xafe4ecec70ec62b872,0xa7538ec39d821d6c77,0xd5761cec20eb72bcdf,0xd921d90570e6e75c06,0x90eca3bd7f3aa054d9,0x3ae836ec00f0ec40eb,0x15836bf873aa80158,0x6cbf3b143aec3b2caf,0xecb0eca0ebd0ebc0a,0xfd90e47e076616cebe,0xe13e9433b344953aad,0x9d9e06e9a76605e4ec,0x6a76907688a9da0671,0xa21daa1da81da61da0,0x1c676b876b07698e9d,0xd876d076c876c076b8,0xc3b48c9db01daa3a76,0x3b70f4eda233b603b4,0xede1219db66a76e99,0x771194cee10ee00edf,0x1dca67949dc81dc67a,0xd01dce1dcc1dca1dc6,0x8777f3b7c8f3f5299d,0xb903bac3ba83ba43b9,0x7f3b804c7e9dd47a93,0x768770877609a4ee61,0xddc1dde1dda1ddc267,0x8fdefe778877816f19,0xf40ef30ef21d3bb4b7,0x538d3bd84ed8cef50e,5]) (by decide+kernel)
def stopd7_66:=stops 56 [0x8a17e313285dbbf47f,0x86f941df96fa8a16fa,0x132fc24650bf067802,0x31327c62658bf043,0x3c14e5e833c1029cfd,0x4bf08b8fe0822e5f83,0x6fa8117e3291fc10ca,0x437c19e0011bfa811,0x97516e123045f833c1,0x47f067aa2eddfe3f82,0x25eea2c5bea2c5fbc0,0xf5222dc9d63f833c16,0x7e123445f833d10437,0x43152fc3da3f87b751,0xbf217ea2ff5045cbfd,0x4647fd41192ff513cc,0xdd45bea084f80d44f8,0xfa822e5bea18a96e1e,0xc96fa89e65b90bf516,0x4bea084b80d44bea08,0xf884e8efc212e0077e,0xe1230847848c213e0c,0x2fa8f]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 314 3831 [0x4dc695cedf568bdced,0x6928ad573d17b214a7,0x8bb1bf4c37b98da828,0x8ba593a4944af1b6ab,0xde93dd3425946d4458,0xc9b4e37563e519f664,0x1a0666c6eac7e3f4b8,0x7aab28b55ab3197743,0x5fe5d422ac69d8b328,0x671a6a8a77254f4def,0x37dfe3f9db85465fd1,0xa97edbd7d318c3fdb7,0x63e5bf96359db91634,0xc8b8fd5cc56f47f517,0x96532b7a3e5c799547,0x73f42a32ce882869dc,0x5d8a33cc5e96493faf,0x62c9646eac649a3e14,0x68fc7e947ee89b0519,0x33acdda5316bc6e59a,0x1ce19f33d16dcec76a,0x828db16bd19561acba,0xf328c85da2d9d54651,0x97bcb9884b21777f28,0xedc468958f946b5559,0xbf9659db9beff1f2ac,0xa3ea96d51e67d8a3e5,0x7f762351b55d10630f,0xb1a6a78d1e5106313b,0xf3bb68dd8546b461f3,0x46bfbcdcef54ec6bb0,0xa3230b8eb2665ec617,0x4edc]) (by decide+kernel)
def stopd7_67:=stops 56 [0x91845cbf09193a4bf,0xe4f848d0665fbc0c7f,0xe61f1fde0a3f848c53,0xd93e33b445f8219d97,0x97ef091fde0e3f8019,0x4897e00a5e4f82297,0x65bbc347f41a8fef0b,0xc70e3f85ec616e782f,0xb2c5f85ec117e38b1f,0xe17b084f800bd93e17,0xce8244bf0f4820489d,0x617e1e93c5fa0dc7f1,0xf7878fe1e9285787a4,0x489de39d1fc3d208a,0xd7885e93c47f06b82,0x8fe0d7185f835cf17e,0x6b942bdb035caf788,0xc115e0d7045fbc4c7f,0x835d117e0d72c57835,0xa3f835c211e0d7084f,0x81225f9e040913dde2,0x13dec0244bf78b8ffe,0x301226f821809]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 221 3829 [0x3b8b3c043ce4693bd2,0xa5fb6e79b8d1f471f2,0xf2995d9e704659e2c2,0x8c8e56075733465bd2,0x29b7874e18714a43ce,0x943fa52a7e87f4f3b3,0xbf4f3d0f3c32687d43,0xf01c0b40d9a9cdfa19,0x139e7e27d4d901c79,0x7a08cf702500734f4,0x3816a1b353e43867a1,0xcfcc7a09937fd8f3d0,0x1822c81dbfe3d083cf,0x8e1e8c1e8a1e887a7a,0x4f269e921e90273e9e,0xf75c9e860a5608b41b,0x81164c9ba73d203d10,0x90f453d14b0116c3d2,0xe981e966b7fe721cf4,0x4f0dfa7a70ecf4d0d9,0xd44369d7d373d40d4f,0x3bcad50e529a69b373,0x94805b07a90f583b,0xa987a603958296822e,0xe7b7f9e9a33bc7aa07,0xa16ff7ac6ea9ea21e9,0xd1cf561bfe0edff1ea,0x3d383d583d483cfcfa,0xea7a787a206c3bba87,0xa1c3e7dd4f500f4603,0xda4f510f480de]) (by decide+kernel)
def stopd7_68:=stops 56 [0x4f1d2fde363fbc647f,0xf97e6211fcc4208bf0,0x404897e0870e5f8278,0xe0913f4222081227ea,0x9137c0020489be0814,0x76f231fde423f82080,0x60912fd0723faa0489,0x41224fa20809137c1b,0xb60eb9761d7185dbc9,0x47c7f27a8fe1d7285d,0x5d875cb17e083ae5fa,0x5dbc9c3ae5d875c9ea,0xb176083ae5d875d23e,0x22189761d7084d875c,0x3f90c421364312c5d8,0x9ee109f044f72dd242,0xbcb47f7958fef291fc,0xec7f046892fde5e3f,0x5fbcc47f04249187ba,0x2492fde663f82a4492,0xfa48c7f491822fc1a2,0x1fc1092421be092425,0x83565faa124976f35,0]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 176 3927 [0x75baba23e0e45da69b,0x4fa907c8725726c396,0x56af41c12a3540c587,0xacc03c5ea517643b50,0x5ac9aa8729bac51b61,0x682b3a87b646c3a70f,0xf7d31fc69fa498d3d5,0xa1af7be997e4aa729,0x7d31fc69e64aa634fd,0x9718d17b6e51857a5f,0x2dd2ed1a2b6dc95b4b,0x8f2efa5e530a74a35a,0xa9a0a2496632f6dc7f,0xb53cf2b5d2e9c6e97a,0xb6e959dd6a8a8dd2e3,0x4ffa7e93af5edbbd7,0x47f0196]) (by decide+kernel)
def stopd7_69:=stops 56 [0x4bf001ab27c35658bf,0xff907f003dd27c10f7,0x427c00c27c10c2dec0,0x3f9a34115ef371fc60,0xfbce45f3469a2fc152,0x820cc97e0d11fde763,0x25f8664b15e0833257,0x3324f800cc97e6833,0x7e3c1045f8664213e0,0xb48fe3c1344f8f04b1,0x217ef3d1fc782009f0,0x60b217e0a9045f8205,0xdfb40812eed020409f,0xfc1020421be0010204,0x49f540812ec10209b2,0x2d0bf9c0812ef8020,0xfc10310bd040882f81,0x1026f180409765911,0x106f000408837c1f60,0x21bb2000204dd00081,0x204db2c88027c00206,0x81bd04bf79f8fe6000,0x81bd0cbf08188f4bf0,0]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 196 3946 [0x196991cb0201542b53,0xa80a86649363cd8da4,0x4217fd25f57fcbd0d3,0x9b8d00aa24f6f35015,0x4df69cfbf79c28eb39,0xbf6a792fbf6537249e,0xa49da9db6d7cb9bec6,0xcb4109d43dbc28e581,0x735a0180ced6a2cf21,0x16986494a794a4939a,0x97af97f536e42760a3,0xdbcc897affb4ebf95e,0xf3854d656791aaada3,0x9284ee156576da6fb4,0xe5aaef1ae7402209a6,0x59213c059abcd27a75,0x6a3aaef3635d213c85,0x61827b12509e82cc6e,0x613c055aba4dd54f36,0x3cb3f1e5f378aaf4f3,0x16c06623cbe]) (by decide+kernel)
def stopd7_70:=stops 56 [0xca177002065dbd147f,0x840ee176802065d840,0x84f8008193e082065b,0x3f82f47e05e8fe1030,0x2ed8142ee0302ec3de,0x2dc1302dd85c2ed030,0x2f180427c03027cd30,0xbd2f1802f4bd0b6b0,0xd601ef2f4446c0bd60,0xb302f60302e4506c0b,0x302f58142e58142f5,0x1302d585c2e50302e5,0xeb02f4030274d302d4,0x14bd60109d6010bd07,0xf149d1e2942f5b0f,0x3cc35a78bb1e284274,0xd00db3c6a01e678140,0xd8f023dcf40086d803,0xf457b6f45f9e05496e,0x3a4fb60078dfb43fb6,0x543f9e06896e781]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 383 3973 [0xb10f0104ca43ed97fb,0x6bfe03305688d7878f,0xd8aa74f53574420ce9,0x6aab2819e073200552,0xd0be03699c283c7330,0x8be195763797fd0c06,0x10c28b788948c3e39f,0xbd2bd74df75a5656a0,0x7568cfe212ad351486,0xec806d037a2c53b24a,0xe9406d3d1b62042023,0x2100002fc7badeacbf,0xc3e779d6f2ffa501b4,0x20a3295616f1112897,0x22fd52977880450404,0x1ce288b06202185f45,0x841f5e216d48f1e2,0xf92440410abe3f8082,0x841b1e4a9279d7ca45,0x6a58730108363f3280,0xf8e78d7dd343fd9c65,0x652cbdbd49080847a3,0x222598d312020e7022,0x99a314804200423289,0xaa19ab09961ce44ecb,0x89de0902073a0427c0,0x26c6d84eb20648cfd8,0x1672cf99d2116acafa,0x9995313be12060e763,0x3f6120c4d8bb1f646c,0x8ce946190304fa1593,0x13623ac0210ee71010,0xcae2316717739d357d,0x6ac69e7147592b676e,0x8bd78aa64e70a8dd92,0x5b6a482039e00209ad,0x23acd6b2485368d57d,0x59ebd756fcb5b5dcc9,0x1acd6300f224df2547,0xba6b1bd8f25535f2f9,0x3d3ec95cc93ee65954,0xde85151d67c6599736,0x5a6c7da9e46934a5e]) (by decide+kernel)
def stopd7_71:=stops 56 [0x2857fa285f9e0450f7,0x30078a1be503a257fa,0x50f6a8a176781a250f,0x3ccf02d4bb1399e2ed,0xc50db3c68a1e678114,0x80f023dcf14086d803,0x2fcf05a4b74078d1ae,0x3c08f3401d12fd07a,0xa03c1693cd01e3469a,0x8bb407821b6803a25d,0xcc16678bb3d50b38c7,0xb86d8746e1767815c3,0xc0921ee781323dcf04,0x44411ee781032cf73,0x83ca7b9e040a73dcf,0xd6811ee781050cf33c,0xdcf02c8799e0590f73,0x9ee10f3c08f7043f52,0x11ee00f0235cf0205f,0x821ae781043dc1fa78,0xf9e3410d73cd0b73c0,0x623ffa0d897fe847a5,0xfcc63e8bff462f2fc3,0x3d18d4bff46332]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 361 4090 [0xdda5cdf79917f6d2e5,0x8f2a6149f9453dbcb7,0xcf3f36ba680ae07e4d,0xd78b164927696792f6,0xe7a7861a4ac97afe7,0x3ed54fa9fe64da920a,0x6e7934674eb32cfb47,0x346d4906073e3db273,0x80c067e799d2add507,0x9b2030054cd9d0f37c,0xa69cd8b24b362c92ec,0x8907073f3db5a94d3e,0x2fb4435e492160da9,0x449175b370624201d0,0x4874113e957a6970df,0xc922b863d7cd3b61b,0x434955ed53555ebc6f,0x45d24281d0822b9241,0x2c5242c1d0ccf23b88,0x4a72d551172114a28,0x292d5a51d8a48603a2,0x4368d4863a4a9a1d14,0xe90133d9fb4b94a6b6,0xc8bed4043040662530,0x5c8ce4e5d4b911bc45,0xaf921e0e920082139c,0xec9b6d2fbabf4186d1,0x2a6201042cd7c8b979,0x95a39e448803a50517,0x8bd5662c743a58ef92,0xd1829f99356625ec5c,0x555315d68755624341,0x9f36b868cd1d926372,0xc3316acc4ed8be722f,0xda921c0e8e157c59c4,0xc6d78d298cae8aeab0,0x2d80442cb13fc4f019,0x39f3b0d0199b3b678d,0x72f33e4397803491e,0xfdd4bc72f0874e0069,0x9700d1009580348ae7,0x6a402184034824f083,0x10d7a425b7b88b8d1]) (by decide+kernel)
def stopd7_72:=stops 56 [0x8fe8bff590bfb5e8bf,0x88f01e89ff4f492fde,0x7fd042fc1fbe8bf01e,0x8f7a58be6271ffd042,0x474b73c3c32ec00744,0x78fe79616ef4d1fcf0,0x405a9b67820d3cdb12,0x893c213e7960435cf0,0x85d8021993e433285d,0xde9e3f8034793e68f2,0x67e5fbd445f406792e,0x47e5cb27dea63f88fc,0x93e92517c47e92527c,0x3c08be23f084f8011f,0xa99b6f57285dbd545f,0xa65d940a98436c0140,0x85fa1045f2398bf182,0x9f184f8554617e2511,0x85fc1565f88d4613e1,0x7c10c0559ef601565f,0xf04105187b80180ab3,0x8296e0820a5fa10c7,0x1052c5f82]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 220 4174 [0x4c32873207d4da5e97,0xaf5c7d8976a48916c7,0x59acb24f6f2bb343ce,0xa09f8482585b02dccf,0xa4a6a8a2d002b00dae,0x3287330b385671a2a3,0xe5fe879f3d4913074d,0x509fcb739d7342637a,0x76ce7a1b3f261b4b26,0x1767ed51b31a80d9e,0x2d2ed9d92c999b100e,0xcb696cf17ed0188058,0x2acc292b3e86cc6abc,0xc2ad1d402b73ef3986,0xa9168567ed22e4abcb,0x3947512d1d40cf9ca3,0xa556da6fbce5b47533,0xd2406033b487540b3c,0xb9c28693cb68eaa579,0xc788a64afa02a049cf,0x19b04992528054092e,0x3a5a8a9a0cdc2352b4,0xe905bc495b0a2a05bc,0xfc787927dab8f0a002,0x24af57fc16f035212f,0x97fe3c4169012d1]) (by decide+kernel)
def stopd7_73:=stops 56 [0x9f0010527c20a88b7,0x8a30bf0e68c2f820a1,0x7c846309f26d8c2fd0,0x4bf27c8494bd4238c2,0x4a6f82181253dec049,0x617e089f230f700302,0x922797a63b185f98e4,0x43089e7bd822797e1a,0xa49c617e006113cdf0,0x87b98f4617ef59185f,0xcc7a3fa49c7f041a91,0x22dc106a4b7041a92f,0xd4de2dcd06a4b70d4a,0xbb0d48427c006a49f0,0xbfe42fc1a230b7b430,0x42bec642fc2ff90af0,0x3321be086643dec6,0xd1c85bdac85d89dc7f,0x3217e6b217f90b17e0,0x6697f90213e03213e0,0xfe0861ee4fb185fe40,0xf8c086f85fc10c39c2,0xf1863f27c812309f0b,0x13ec7]
set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 262 302 [0x551283505ef26bfe9,0x47571d4a0d0120cc14,0x647a0d420d206a607e,0x9cfa83688360987a0d,0x41c0d5341bcf528370,0xe6275763d07210710d,0xb00541283a883a1ea0,0xec6a941c08cc12106,0x378837060988360ffa,0xec6a83a8839883888,0x4a0ee182820da00aa2,0xe42b0841e04e7d41d4,0x743d41ec41e82a7d41,0x799e94cf20bf4c7ed0,0xcf4107a10780a56106,0x31fb1e94a0f620f214,0x55aa5caffd3e9b97f5,0x4a4b1bba752f1a0f82,0x65283f0941f44e6af5,0x4007b881e83f89a0f8,0x2332e9420456df6be8,0x1085a83f8841894d08,0x4f7113ec0413dcd3ea,0x87bf539f6a10017afa,0x3f89a10a0d3210780a,0x9997f6df6be84301e8,0x44884411f997f52843,0x4218421405ccccbfa8,0x502029e2508a2d3fe4,0xa122a0eb0211821160,0xe679d601ae4211c211,0xae879ede679a120211,0x127b7884886871ee05,0x84a884a084989a5092,0x12c212405046528310,0x33a1261ee06684b89a,0x84a0141884111a5063,0x10983d4254cd2]) (by decide+kernel)
def stopd7_74:=stops 56 [0xc5f0bf822bc2fe50af,0x3e0a9185baa185d98f,0x6397e84b184f93f461,0xc1639ef6058e57d81,0x7deb63f80182c737c1,0x3125f9a16397e4fd1,0xee303425e89a4617a3,0x86f82b030e7056061,0xf86247fb01892fec0c,0x425f89a6c17a269b05,0xfc3423ed80d097b603,0xbec142fdb582bdb582,0xfc1582bc1582fec142,0xfc05827ec162bec162,0xb0109fb010bf07ed82,0x8c2fd0a630bf9c30bb,0x13fcf710393fc9f246,0xd0c35c40e0861ee086,0xc7ae97e231185f881c,0x4f881cb17e207045f8,0x4623f881c013e20734,0x73488b2c9f0b48c2dc,0x860b2cf]
set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 297 1117 [0x9fb1f94f284c092b53,0x9c109b03d09a109932,0xca79a13a2aef9363d0,0x42804e4d8f427c4278,0xac6942784204426437,0xb10831284d1ee68509,0xc4284ca140213e2509,0xf69425c427442703db,0x43b3c95602a16fb9f9,0x209f50a32342104a14,0x851885089c80823a85,0x107612832085288520,0x298428876390a10041,0x710a533bb9e7e4e774,0xd5285488540ebf250a,0xf3e550ab10aa00543d,0xe10ad10ac09e207562,0x92a1622160250af10a,0x1a160216421503adc,0x1285a885a08598842,0x456eaf216c250b010b,0x9dee1bc90d0b73d42a,0xfa85d085c885c0e93a,0xee69b7df5285d99a4b,0x4a0fe2170169f60209,0xc942f442f02f5f0104,0x82217c192c121583a9,0x8d0bf134a132217800,0x268f50c110c010bc35,0x568ea7218421782694,0x885c9abb42b874f928,0x4887b807b7873e069f,0x218847750c3127b808,0xbc1d5c74bb0ee4a18a,0xd9a174216e21682b42,0xc6126c7a180217a7cd,0x7a943204e7dcd0c710,0x8864886308650aa192,0x650864086388660865,0xcf10ce121e86685d28,0x433c2e6e86609f73d0,0xd1339a1a017cd25d3,0x4350434c43484318b5,0xd2e86a99f942280110,0xc4fb42285508a10d32,0x4e69432]) (by decide+kernel)
def stopd7_75:=stops 56 [0x6597e085965fbd7c7f,0x1a4461ee005964f961,0xf6c0061bed810c3dc1,0x30f71809d27c1e2309,0x10c3dc014186f8228,0x81aa30f7406861ae8,0x187d8c485f82bc117e,0xc2c7b82181473eed02,0x433e1ee6810c3dc10,0x3dc10c086f800430df,0x61ee0af045b82bc10c,0xcb187b821890f704c8,0x539ee1110430f7040,0x2187b820f28c3dc10c,0xc0a39e76810c3ced0,0x782187b8207b8c3dc1,0xc0a09ee08602fcf708,0x861ae0010c3dc10,0x7043021ee0fd0430f7,0xbf043019a7b821810d,0x858fb04d8c2fc1c658,0x1858df0508c2c7daa1,0x80c2c6f822c613e08b,0xb1be686163df80c27f,0x61185b8c2c10df0030,15]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 237 4310 [0xde24529f52afa9c869,0x38d94c6939363dd31e,0x3ed36a73cf6f2bf90a,0xfd0a3806207ffd4e49,0xeb17497f40411334c5,0x2727b7844db32e7985,0x62a49b4be73cd9cedb,0xfae475b3b308f01078,0xfcb7b210f0c565f292,0x5221d03123fe14805,0xe0313417ff58cb8eb8,0x7ac9734b52e5327c2b,0xc03ae814804f5a6b17,0x2579e22f788b88a648,0x422ffa48b892320ebc,0xff8a2ea48970a22cd9,0x98394925c0c5045c45,0xbc248b03ac8214900a,0xcc7f45095632d27f70,0x4408668044083131f,0xce7d49de062c653b28,0x75a0293015430b736,0x972f595e234c798917,0x90c59ed6f42bd01044,0x694d9ce3b306cd3e97,0x18c17b05105c9573b0,0x26dcd7b0528105d1a4,0xb32dd9e765fb6b1ede,0x2d4e4]) (by decide+kernel)
def stopd7_76:=stops 56 [0x707e8c447b801888d7,0x72fc622086b8c4410f,0xc6342fc73e30bf1810,0x21ae31a16e6860437,0xf8cbc10d7c030b7343,0x7c30417e26b1fc3463,0x7632217b20617a3041,0x437c1fa0061be6061,0x346009f0030219e006,0xe0fb0030de0026b27c,0x86f801820de003041b,0x3221bf2000c3764001,0xcc00186d801910dd00,0xd8c7f3208fe0065236,0x3f8474616e11d185fb,0x16eb0617e3191fc78e,0x38427c6033421beb06,0x5cc60435c632109f1e,0xfeb060435d60c086f8,0xe35b185fbd947f2ca8,0x5a05f82a05f8594616,0x813f41117f40b17e0a,2]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 332 3954 [0xd10733852a6a0c6849,0x22166744284d202219,0xaa6a83500c7056a218,0xa1b621a42539852c02,0x3e857c888519d39a73,0x814b80ab0022086708,0x2201e885086c04f2,0x801571283f057d0885,0x1060044091c075f029,0x53225106004411061,0xc21ea111da80ec221a,0x7dcd543b4c9b1eaa21,0x800aa05340320221e2,0x22242222574a220008,0x21ec77a11015f800aa,0xf7131a11222260088,0x5535e6c7ba87c09f5,0x2511433011043e4435,0x84460445c4a22c222a,0x43e801107511333443,0x888d088c803b014e89,0x87d8aa23a6a88e088d,0x419432845088700220,0xc44644e687e014f1aa,0x41942bf43f40154422,0x29f0195111e029c2ba,0x202ba511f004400550,0x4601caff0055112111,0x800889887f00221de8,0x12411231122111b125,0x9291a11a2238241961,0x28918893087f815008,0xcb889186d289186d,0xb83303a88001508847,0x6bd08f111d03960226,0x4e273440401100a705,0x253440842402833222,0x894454770ff734a228,0x171343ccc9ffa7a881,0xce022086199e7f4dd1,0x9499f344a044584460,0x8588820ae5289501e8,0x220a47ca0a6222e668,0x4a844184310cf3a218,0x1043144460ce1f9e74,0x15119ea944ac442801,0x6704abf7349b1e8940,0x67fda2523b85466a90,0x5e08ca2258077c08c4,0x225c225a04180cfa0a,0x9089896a689816a25e,0x2a089a033f0899889,0x46311371136113512,0x67004e113804640466,0xd889d168cfe2272244,0x89a0896889]) (by decide+kernel)
def stopd7_77:=stops 56 [0xcbea085f2fa8073cbe,0x52d02f81502fa8028,0x3540bea088bea058be,0x1409e0140bea178be,0x3d2f680334bea0109e,0x7a58bd05284f4bd041,0xf4d04f4bd09ea22f42,0x3d274004f4bd09ede2,0x7a0cd2f427a109d001,0xf4002e49f040b92fc2,0x8bd05282e4bd040b92,0x2e4bd05ca22f41725,0x74002e4bd05cde2f4d,0xcd2f4172109d000b92,0x611fc1c61cf2fc1720,0x838f217e0e37b397e8,0x45b8207196e081c65f,0xe3bc5b9a07196e0e34,0x7e0e3084f8007193e0,0x7650213e00a13e08a1,0x4b17e1ad045f86b5b1,0x9f7b48fe1ad344f86b,0x461fc35a00]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 267 4412 [0x946d4888da419c049,0xa8aca2fa114dd0cf61,0x2da229296821708303,0x4a492aa24972295a49,0xad495a4922d082ec5c,0xfb4b310a4e30829624,0x6495cfc6a00252d0c4,0x4f4dd5a5593fe8b317,0x6dc925b721374da5cb,0x495a59263e56924b2b,0x93c924ec85256a4ad2,0xd5bf4ecdeead20c458,0x4041df815205cdbb4c,0x245248e83b00298023,0xa434ba4834e492e5e9,0x888692d525a924b511,0x2791611488d4054a27,0xc7a5219d09e9bad483,0x80410b97f6d24982a0,0x2a6125c0410a846202,0x44630ba48491e07610,0xfaa44640924920a9cd,0xcc079129415407b789,0x138f6daf951d447d9,0xaf24db9e73fbe7b785,0x4905349c94e69697b3,0x2bc3052c4d7a53]) (by decide+kernel)
def stopd7_78:=stops 56 [0xc7b801752ee00564bb,0xda05e3edb1a807d879,0xbbb40a01f701217e,0xc0028067800500dfb5,0x63fc012397e0a00437,0xe0026cbf0b3c027ce3,0xfc2013eaa0176f6b1f,0x12f60036cbf0100b19,0x110437c29700bb800b,0xd0bf9d00bb4328ff0,0x105f60805fa19c7f8,0x806f18805dc0885ec,0x40106f008020df07d8,0xf010221bb200403740,0xeda3f980100db8c009,0xf07885649f0ac942ed,0xb25dbdbc7f0ac82749,0x82b25f8566e176802,0x93e002b25f9a0ac97e,0xd4a176159084f800ac,0xd413a4f83c42ea4f85,0xba976f731fdee23f85,0x200]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 329 4502 [0xe558a6208d81094929,0x5855267fd9d0c51510,0xb9106f4ba660aa8e4c,0xc0238399136d42a908,0x5c34518f6f1533d6aa,0x88da0556546ecc9cb6,0x2d8f252a52d1078d7f,0x36cf3a9676d4d804c1,0x17ab5bf46eacd87051,0x516e6c03f0aed48558,0x82ae3da5433a62855a,0x8b00ae2bb725f76fc9,0x4ece58a3b1015713db,0x1b05769273f326f93,0x529d9cb142af27b716,0x1ee182b02737064851,0xf85646f6b6158802a1,0x9931b7301042b4a668,0xa85624c6dcc90c8a15,0xd31806402a36e2967,0xd0efd5240790ab2767,0xf37cf7d2999bb4b601,0xc5593337696c03405d,0x4c0359df9a4a5b3e24,0xa404108a357d2b3669,0xdf4a8672c6c814b06b,0xf133980670322d7fdf,0xcdd3fd4a8672d35804,0xaeac9dd7fdf49b4ace,0x59d856a74648568756,0xbe9d9db1b29ac35d29,0x11632efa66b3baffbf,0x290ad89cde18067163,0x9eb18dd06f4cec2b71,0x35bbb009e5749bd7aa,0x9bf7d3d433c63615a1,0x687fbf61f9fb363ed4,0x48b5692cad0f21f75e,0xe004e0e9aa3cbd8796,0xdb9446f06dc81c6046,0x135336dd3c66ba6]) (by decide+kernel)
def stopd7_79:=stops 56 [0x4bf041752fc2eb70bb,0x5d49f001752fcd05d,0x78a4a49f0ba8427c0,0x8bb2809d27c1e2509f,0x3450fb6c0b52ec4e6d,0x2bdb462fd036006fb6,0xd8d1b681b023edb46,0x6d036006da06df0db4,0x18bb40da31f681b043,0xd85f275a06d18eb6d,0x3604e9b681b03c4db4,0xcbb6c0b32edb182ed0,0xd815c3ed0362edb21b,0x6d815370fb6c8ae1f6,0xb6d805c36db0d5ee1f,0x1b6d81e370db6c12e1,0x5b92fdb242fdb0276e,0x97e0f1044f96e47f04,0x1e497a0813a4f8204e,0x4bf3258fed81625eb6,0x82a4bf4409d27d1027,0x8274bf07882a49f078,0x99147f05482749f054,0x2a5eee5f82a5eea5f]
set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 227 4543 [0xf48d00687758f5cc65,0xd8f0f197e598ca452a,0x927eda9d7db9e9e53c,0xfa5399b4f37b7daf24,0x307e5990fc847e6fb1,0x8fc954da57455abc76,0x36c36a6bfd28e55e59,0x6d693e6ae924dbd1af,0x7957a6ae75e6c79b5e,0x75ad1d900a1fe75e6c,0xb9535e9967943cb3ca,0xea95030febed2cf2b4,0xaad5468a1f6a79d5a6,0x88e21493913ec5a428,0x6b91d9411c82a0f04c,0x8fc47f94a07cafb93f,0x9814d011cc5a0f08c8,0x9634d341b9e8ef751d,0x7f93754be4df64aa6e,0xcf293c9d1bec932748,0x487e98fc93cf3946fb,0x133accba626fb37de]) (by decide+kernel)
def stopd7_80:=stops 56 [0x4bf054fc2fcd02a4bf,0x5210bf000a927c002a,0x1ab8274bf0548427c1,0xedb041cbf1ab82749f,0x6c25f2fdb342fdb4e2,0x9d37db1a086f897c7f,0xd801be6813a4fb6340,0xfa1cc7f6c1272fc31a,0x54bb6c03e1bed84065,0x1be8751fdb602fdb08,0xb082fef02749f6d782,0xb442f5b482f5b082f9,0xe93ed800433db422fd,0x20df6c0fb006f0004,0xda400375b00106f360,0x6db63000df6c0221ba,0x801bed805236db1800,0x1ac93ed804237c212d,0xff1fdb2c2fc6b22f80,0x80b536db041a79b61,0x65810df6c173086fb6,0x749f0ff8be1ff084fb,0xe8bed8c03c4db07882,4]
set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 286 4582 [0x8dc09baa5cd1f65d3,0x75c8ece08a6a08e82d,0x50e7df8f6f1f4eceb8,0x67a846a8929cd10a45,0xf3d4536047509308de,0xdf648d93244c99678f,0x9f4b31f91b1f5e1364,0xac943f4ddb7a43f70c,0x3cc0fda9357be43f28,0xb9a53274c9bd6c4ce9,0x8eb2943f4de87e9852,0xc7e997b1f993a60a4c,0x159a487e6fb21fa7dc,0x8ccaebf7f7cc61aca6,0xa53ed191d2a7d87fdf,0xec3f0f23ecf9887e6b,0x3f1a4dbb151d0fc953,0xde3b40efbd53eddf56,0x77e5b1b1fd72ef29ed,0xaaa85bbf6e3f2550b1,0x41ff7d3c9540c51fc7,0xa1629ac6ebd36af1da,0x61da81fd7dbdf495aa,0x152d21623ecaa162d4,0x91a2ac9d2d350fc4fb,0xad4a7c86cd03264b7b,0xc790d5e03809e501,0x89b321a44c81b3480b,0x44d1f30a48d27a06ce,0xed98e53c3d5a447615,0x198ed9a7d79b1e3f8]) (by decide+kernel)
def stopd7_81:=stops 56 [0x5a9b6d83725fbde47f,0xfb60dc8274df6c09d0,0x9d27d0e209d27c3723,0x92cbf125942ec3720,0xec0092c9f125a22fc1,0x3327c114ccbf299942,0x402b32cc56650b3005,0xcbf1598425c00acc97,0xd2565f98dc7f0578bd,0x9a05796e0af445b82b,0x84f8005793e0afbc5b,0x1b96e0af17b96e0af0,0xbd96e0af49596e0af3,0xbf96e0af7be96e0af7,0x15e4b8005796e0af7,0x3e115045f82bc212e0,0x968fe115bc4f8454d1,0x9f08a8227c22a009f4,0x127c22a92d27c22a88,0xe50bb11c8227c22af8,0x4a9f6501460953ec3c,0x9f6508760953eca640,0x668a0254fb2850704a,0xa0040953eca5e04a9f,0x8000254db406812a6d,0x4604a976]
set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 215 4578 [0xabd21911f8087e9fb9,0xa091f907e90c89a641,0x912a69379b921a11f,0x36241227948107a4d2,0xa54d48fe991fa43824,0xe3290e823c1ecb569d,0x47a0479121f2a921,0xea6d21e12221221122,0x29ce7ca44657f2537d,0x63548944a4482f9ded,0x91419489c488f26522,0x7511ec488f42452652,0x904780415321e189ce,0xb17ce1430ca522a047,0x2932948a0ca44e2522,0x454245c245a2458252,0x642b48c448c048bc4a,0xa2539ca7a468246624,0x9ca523732948d8ca46,0xd81e2091d091c891c0,0x7d723b5829c023e091,0xa6523d3548f04e5549,0x6e65291b1948d4488f,0x8ed808fc247c078a24,0x89200548fccaa5f5c,0x7e2488269218921092,0x46129a480248a6a9a4,0x921092385f54d24112,0x2dcf492492daa49026,0x94a692596a721924a,0x8c4d79864a49a26926,0xaf48]) (by decide+kernel)
def stopd7_82:=stops 56 [0x4cf480952fcc9608bf,0x97a0db04a97e001025,0x254bb3248fe0b104a,0xa5dbe0c7f680952fe7,0x4417d8012a5f885412,0x9804a976095885e825,0x7d8004a9bc1ff004f,0x25441bc0012a20df,0x95886ec800095374,0x8ccca17a6000254db0,0xfc0140519be179285e,0x827e5f8209f97e8791,0x3e0027e4f8009f97e6,0xe5e914437a5e84fc21,0x988fe931285f84ed25,0xd97e082765f929c7f4,0x9d93e002765f9a09,0x216f68a17613b084f8,0xc29427c014c86fa4cf,0xbd43d942f4a3e1c9f7,0xecb70a5942edf1250,0x858fe00a10ecdf0689,0xb7040d12fd50344bb2,0x344bf068a22dc10344,0xd0]
set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 249 4686 [0x20c4d971ecfb164cb2,0xdea23f8a8526ff60d9,0x4594324932965edd5a,0xa51961fa764e4a9692,0x1fa4da46928c32661f,0x49b2ae93a2ec95933a,0x85925991324bb77a36,0xde311b264c4292ad5e,0x19ddba52564e52ae53,0xca9b2ae93a48ccd92d,0x44c9b72a46c9ef3a48,0xbdeb21654db36ae91a,0x7ab285143cd8f24cde,0x54cdb1e41e02a1ed5c,0xe8004e089e70ad8f1a,0x1382a54a02716c7949,0xd30af6d4ca3c3ed210,0x2712000fd8fb6d1f,0x5a970114105602e689,0x90a9e95697bb6f13a,0x24991a1e5d35a2fc4d,0xedafdbdf37dda91ab5,0x687a63ca1e9363c934,0x7051468f6f2d2a4cb2,0x5fb53cda6fb2134b37,0x9a65928eda0570155b,0xb53cfcda]) (by decide+kernel)
def stopd7_83:=stops 56 [0x49f000d12fc1a3f0bf,0xa2109f068842fc0034,0xf5f1650bd2b7942f81,0x941c9f3050bb7c6942,0x139822fc6a250bf139,0xc013e3511fc4e688bf,0x5f18a17e177285d89c,0x5a9be93505a93f18a1,0x8205a97e2af1fc0140,0xa4f9a05a93e5816a5f,0xbe4af4000a1be0016,0x9f7681143eca242fca,0x21be0011437c1140a3,0x83a727c2ce509f0450,0x9f0459427c13650bf2,0x58942f479250bde050,0xfca22086f802888df0,0xca041cbf1558fe5991,0x8a0437ca342fe7142e,0x286fbe3c7f3268fe6,0x9b942ec24e50bf0c68,0xfe00a7c37c40650bf4,0x14247f7c88]
set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 224 4717 [0x42b916ad2cf28fbcf,0xb459e923dbcc91476e,0xcf250ae89a5ab56b2,0x7f7d3cfbeb18d8f018,0xa6415ee7df2363ca6c,0x3c9d2f3df679a76fb6,0x567f7cad4979f3b3cb,0x6a7fa56d79271e156a,0x7ee4ebd2349a56b336,0xdff53df9ffbd1a48a6,0x7f7d368d14fdc9a7bf,0xb0b06ecf5254d7957e,0x5a5ebfed7c9b17f42b,0xf75b9cffc699369ede,0xb73f6d4f39efa4df73,0xdbc0af0efbf1c506f4,0x7b79695d49bec93cf1,0x680c05aee79e618a14,0x9b1fdf9ffb3ca415e9,0xc9b1ea5adf73efb764,0xf3b539fb8ebdefe7df,0xb7dcf4edf6d0ab5324,0xfb8649b1f69bef32cf,0x33e]) (by decide+kernel)
def stopd7_84:=stops 56 [0x105f94bc10dfc050bf,0x885ec8285e94105f14,0x33c014086f94845f94,0x286f02cc013e00a04,0x14106f002820df07d8,0xd9000a1bb2001437c0,0x436cc00286f802910d,0x50df005291b66001,0x23a50bf005211be109,0x10db2228427d6142fc,0x437ca6a5021b617728,0x942fd614086f85cca0,0x43ad2fc2ca50bf1ad,0xc7f049392fc75a58bf,0x8ad4213e0856a5ba4e,0xf7ca8fe7451fdf263f,0x15217e0888a5fbe5c7,0xcbf49e8fe93d045f85,0x365f820a28437c124e,0x541452edf323f85141,0x49f1e6962fc10f34bf,0x1a4cbf003cd27cd0f3,0x4090bf0069327c1]
set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 263 447 [0x324b2167dcedeffb5f,0x4295d284004e02be33,0x610b0b3be027094309,0x42a7449b4550883bd2,0x24694389419dfcf2d1,0x99f697defe7a4dc211,0xcfbeea50e5a93d093f,0xe00efa77c2c12d49bc,0x22c374a244a20cf28e,0x138cf560271df49c04,0x8c92d00e0816015ed0,0x8247c1dc401380b08c,0xc251a25182516574a2,0x203961a123e251c009,0x13df49c45508c3bd26,0x89479df9e6cb470a9f,0x25a6a8893185870943,0x484a444a4029690154,0x72108d23496c07084a,0x2c331b2528252677d2,0x584a548f3c92007720,0x38677ca54a604a5c4a,0x5f9e3b981620aa11c0,0x72c3c4970ae0e209f,0x883bf6a4e8211e24c8,0x253212420ee857a52,0x5a9b73cf4a68d4d858,0xe0e29df4a70cf2a536,0xb9f6a5040eea212057,0xdbea534251e24fe67d,0xe84a74cedccdf3f539,0xed4a74b734850b7349,0x84a78120ccf3edf6dc,0xbc05c4831d0fb73248,0x908253e6694f849183,0xaee4b890a254009080,0xe79b55cf254a84b43c,0xd29f33e76ba1e94f05,0x2a2131e94943f250fc,0x8182c2c5139a4da5]) (by decide+kernel)
def stopd7_85:=stops 56 [0x8e7da0b45da0b408fb,0x2c5fa00458f740082,0x102fcdf40081ee6fa,0x22fc72a3f821ca97e8,0x45112fc11894bf43e8,0xdf400a5047b94447f0,0x822fd002f86fa03408,0x2086fa00008df0b4,0x2f92be3022be3022fd,0xf4408fe8014a10df04,0x5176815163ed0026cb,0xd0022fd00284b1f681,0xfd0702c6fa00459637,0x971fc72e58bf164962,0xfa03458df4088b1ee3,0x58df0b4962fd016f86,0xe3162fd016086fa000,0x52cbb400b12f63162b,0x9f408821be8831fd00,0xe31a27d0159c9f40d0,0x76c7f8df09f4020327,0xa49f1fd8ff382d25d9,0xb48427c005]
set_option maxHeartbeats 0 in
theorem stopl7_85:stopL7 stopd7_85:=stopg7 (stoph 263 4771 [0x74fa29f4b32363c732,0xb4258d4fd997114b51,0x50cd8858c2532aab93,0xe6adef5cb2533449a5,0xe7b492e989b24bd24b,0xfd9e6eba925c932534,0xd26b1e28c2590d1d55,0x920890e058e24a8934,0xd451ab2e30c64b9e96,0x26fb2496a912204cb3,0x1b1e392ccc327d0a55,0xe8739a7d4fb91cc8db,0x81392a4bd242bdc925,0x6a534c9b2a55e6c82c,0x21aced4ed452534e65,0x5e8d256af8c95a538a,0x940859235269593157,0x26fb4e66c7ba937d96,0x576490a469577251c9,0xaa4020819b059402ba,0x9eb478ce90c980b4b0,0xcd2a6223911e7f7ac,0x9b10b2c4a765f126cb,0x7c6e74948a72b66727,0x9124a167da27c494a2,0x3a0b3048a4df64937d,0x5655b472a1ac9b]) (by decide+kernel)
def stopd7_86:=stops 56 [0x89f40f9d2fd03e6cbf,0x7d02c27d03e7c9f410,0xf50722fa30423e3042,0x722fcc8718be401572,0xbde43f46e45f721fe3,0x55c7d8c1572f487318,0x87f1fc95e3f988c5d8,0x712fc109c4bf24d8fe,0xe288bf138962fc14a2,0x7c11a54bf0027127c4,0x8425c00a5c97006952,0x7e5131fea07dcbf14b,0x6f8ff501be5fd449f9,0x117e2271fea102cbf0,0x5f8296a16f50116f50,0x4fd4445bd42c5bd42c,0xf503ee5bd4084f80a8,0x96f5127e5bd428996,0xc76a16f501be5bd47d,0x4bd411396f508165b9,0x1f463fd4084b80a8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_86:stopL7 stopd7_86:=stopg7 (stoph 380 717 [0xe485a606271253ea7d,0x444b84b5293f895508,0xa4255a25c447472840,0xca27a5c625c825c625,0x202625d025ce25cc25,0x8552b511cc2be3a5d2,0x589720966894ae44ba,0xee12976880a0976097,0x2789778934da39a252,0xc44bc0249305c8e700,0x79897902448944e04b,0xe25781a1c3bc824509,0xd44bd04a27025b2259,0x9e25f025ee25ec1b4b,0x25f225d625ca22c423,0x84a5fa25f825f625f4,0x4c004bfc35b8d0e4bf,0xf8350832642d342a94,0x4af44ae849ec470c39,0x884b6c4b684b404b38,0xe80980897b094b9845,0x7b89780977846dd868,0x2e7118611d11302129,0xc2a448b0972e0d2ec1,0x88027894ba046184ae,0x4c083698087497c097,0xa912244bb44ba4af4f,0x257c091825d4256416,0x6078e675123448918,0xa60a124c2608092226,0x10260e5b3f0f4c189f,0x9f8926092407a61226,0x396d1df8d4ddb91df4,0x4c2c4c28ca5015136f,0x5f3d30d1d30684c30,0x8261c078e1174da80b,0xba924e0efe0a74092,0x25121ba501733d30f,0x21294060b4ba622262,0x4c40642892a1170d31,0x1e4045d36974c344c,0x9403c009858248898a,0x30262e2531613150a4,0x21b808824a98c856a6,0x5d31b0a98d16a4ba62,0x854c704aa3c0840220,0x9298f0249045d298e,0x12263e2a5d44960493,0x262626202034262e25,0x34213201298f16a630,0x1104c884c84b47820,0xa94c944c904c8c4054,0x306c4ca02a64e264c5,0x6520f04117495d0110,0x292540f08264e26462,0x89405c40584c584ca8,0x2092a65a15a9960995,0x88174c6c2a65c5a02,0xa997894a0300f0a10,0x998880c8992045d330,0xb4786004412992849e,0x4f374a656266427aa5,0x49713312d4cb04068]) (by decide+kernel)
def stopd7_87:=stops 56 [0xa3f82cc6125f92f47f,0xe59b1fc1660df2fc95,0x5f82cc117e0b344497,0x213e0b305a93e0b344,0xbec117e0b3084782cc,0x70bf040df2fc5f63f8,0x6fdab85dda0570fb49,0x8f8fe0825c37c002b8,0xe17e59d1fc48f70bf3,0x2fc9623faab85d826e,0x5dc2ec16370bd06ddc,0x3f98b84da20970df0a,0xf821a397e7a31fdf4a,0xa22c7f7d38fe3472c5,0x9447f7d48fe092825f,0x5f9454b17e08a2a5f9,0x5485f827d697efab04,0xa0bf37c10354b1ee0d,0x962fc1035421be081a,0xaa58fb04d8354bf446,0xd52c7daa06a976a81,0x21be08b06a9637c142,0x490fe580d527c1aa58,38]
set_option maxHeartbeats 0 in
theorem stopl7_87:stopL7 stopd7_87:=stopg7 (stoph 231 1175 [0xbeb91e1c14f024ccc2,0x6685a3be8346053754,0x94496a4ba036266a2,0xe2f92a6705a99b899b,0x33cba672173c7881b9,0x6765a5d01c1335133a,0x3c27a67867974ce42a,0x74cb501f3be99b16a0,0xc40804cf04cec4c404,0x4cf4b533a2d4cdc474,0x524ac1e2414f424c0c,0x85d30f133f133e152e,0x40b4c0c4d004da810,0x98799b73d9a62867d3,0xa66a262c261a6698a8,0x8b8944899f09a08e87,0x20267e653421341129,0xd4088cd33b131833a6,0x698c8982854c146e3a,0x3c50dbf17c953062db,0xf287e698d05e98319e,0x8b953071298d898895,0x84098396d3431526db,0xa9848ad2db76698e09,0xcc9533903dd4c7454,0x131f13dd4cf04c784d,0x106da3c59ed2881332,0x92c2dc7a688663d29a,0x1c92e23c92d134523c,0x354d18c874d18369f2,0x26534813480ffd1347,0x589a509a285a690269,0x947a9a609a609a589a,0x9a692653f63f39f9a6,0x2c4d34cf3f539e9a51,0x1fd86ce134e0b4d]) (by decide+kernel)
def stopd7_88:=stops 56 [0xe8209897a08262c8fd,0x2f41031cbf04c818e7,0x833dc10774bf040c7,0x608bf04c8112778264,0xd9029cbf065b22fc6c,0x51cbfb4c8bf0a1b22f,0x7e099163dd9642fd90,0x5f97e10f645f83dd91,0x4a0991eec82825fb20,0xf04c821be0013237c1,0x84f7042f12fc115fcb,0xb485f9084117e09203,0xe143485f829d217e0c,0x4485f851d217f69217,0x42fd2162fc1242c7be,0x80bf2fc21e90bf07ba,0x82941243dc28290bf4,0x97e0920437c002486f,0x44897e57f485fa42b2,0xcbf1788fe2f1485fa4,0x384bf2cfa42fd20bb,0xfc84290bf488932fd2,0x242fcbd690bf484d72,0x127c2fcd]
set_option maxHeartbeats 0 in
theorem stopl7_88:stopL7 stopd7_88:=stopg7 (stoph 250 4942 [0x41a2c38c0b2b701782,0x1c059239cfb2de10e3,0xe0b2c38e005e095962,0x85d24f3af65fde9405,0x9c16acb9e78838f23c,0xba106c2c390095db8d,0x1659072406da5b0a6a,0x83a30aa3cb2ea5872c,0xd485fa510f0c8ff728,0x541c419358c8b2fb41,0xbaee90875e2500a417,0xdeb180a46507743b50,0x160e50011cb7b44986,0x170072a00980834651,0x25a5e7dc5e80864658,0x438590f54673e58808,0xe02f04582660268164,0xfe905da05de1617511,0x7a5c68fe26a8f2cb22,0x78d33e5141770585ce,0x9f10b27b41a902112c,0xf8058726572c449ef0,0xe072864478c0483164,0x72a6738f1c0946008,0x352c9b0f1e09480098,0xe41bd04d404d02c05e,0xf42e70b0bc0f428473,0x57a5e9662cc0540d8f,0x8db126c41788177858,0x4183930b27c80a2eac,0x459093e613e216144,0x13ea161b8024fa]) (by decide+kernel)
def stopd7_89:=stops 56 [0xfa90bf00909f0090bf,0xcd2fd20427d2042fc1,0x25f8244a832cfe480,0x4be040cb0809fc082,0x397e081960a73f4104,0xb0759ee08a025f8205,0x45f820658234ef040c,0xcbd088820659fa8970,0x4bf07b832cbf088832,0x1be001032cdf065850,0x90bfb41112fc1032c2,0x13ebcbf0448b2fc223,0x8882086f800888237c,0xbf046292fc1130cbf0,0x7a083ca0a73f513608,0x7e0f705397e1e50539,0x7c0020539be1410539,0x291fc9863f82053843,0x3e0014e5f9a05397e6,0x2b97e0a7084f800539,0xda0f297efb1045f824,0x7c0020f29be1e5c85f,0x97c083665f820f2843,0x10597e08caa5e820d9,0xda0fc117e084165e82,0xb4082867]
set_option maxHeartbeats 0 in
theorem stopl7_89:stopL7 stopd7_89:=stopg7 (stoph 284 5008 [0x703940449f6004708b,0xe4026c105d6136d404,0x9835088d4a106e205,0x26058d4627ed809810,0x23954026042f44fb80,0x9809b803219ea1ca80,0xc008e09635301b9017,0x2c465ea595b817000b,0xa80094a0268072c0e,0x9a05ea425928e0f56,0xbf77a5251c21500256,0x27005e0b217493d8bd,0x5bc764f7a522cc510d,0x90518a24d5d11a4e4d,0x55d17a98a014659641,0xe5571d63e943196a02,0xe804732ab97d6a2c95,0x804c0da3352a31388e,0x93a7a5cb51a313c8ea,0x2f8c9f3d3278296a01,0x559d6ff32843ac87e,0xb150498cac05e32651,0x24ef4722059715c5f4,0xa6518590ba9f5f5a8b,0x75a05593290d528b2f,0x29b1e59a6ea97e8634,0xb928ffe9e00164574b,0xd0b32add744d0a095a,0xf48a5ca1ddd6dbef4,0x82e3da8cf92ff7a33e,0x304a602ef03a313118,0x3082ef0894807ac054,0x6d2e58a4b949480854,0x29cb8da982f40b89ba,0xf662925241eb415101,0x174ca3aef53cd]) (by decide+kernel)
def stopd7_90:=stops 56 [0xf800414337ed050cbb,0x2fc10d4cbf04143086,0x22c7bda0590fb04899,0xbfb40f72fed162fed0,0x47bda042c73ded0504,0x237c1227cbf052da0,0xf8d4c7fb40821be02d,0xf80b45fda345fda045,0x6819a5fda084f80b44,0x17e09f665f821b597f,0x84113e2fd044f8bf41,0x2051cbb059028e7d8e,0x4147086f800414737f,0xf70489d2fc109dcbf0,0x8bf056321de081a390,0xdf217e0b2163dcc560,0x14a0b21ef902825f83,0xbf059021be0016437c,0x4a8bf041832fc1026c,0x22fc10284bb04a8bb0,0xf80227c116089f0458,0x63dcb02fcbf087962f,0x26cb7045be1ee6811,0x41832dc1]
set_option maxHeartbeats 0 in
theorem stopl7_90:stopL7 stopd7_90:=stopg7 (stoph 314 5066 [0x23839a631ef05d4117,0xeea47fc7b78f535740,0x66d515540261d070d1,0xab2e5f3fc147bb11f7,0x86465c8bbab92b1b47,0x2afe23cb1f17d4d300,0xdc5fd18fc9665fdc97,0x2bb78bfa93f2a9875d,0x51eaa3a7f78b90974a,0x73ddfd9cd6638ebc3b,0xe27a5ca37e0f2ff7ee,0xfe8c79baa9e65fdc9e,0xbac2accdd5267934e2,0xad43690124c41e4010,0x91d638f6f35ee3df83,0xb3cd5e4f8b2bdf47dc,0xdcf98fb8f7f1d0ffa3,0x28eac23c11e5fd1c5f,0x12a0eac42f26f8e225,0xaa92e5252c1eb81514,0x980f5e0952746213b3,0x8ba6daffa65b397292,0x59fb384dd36a6345d8,0xbef8ab39e724df7c54,0x3d8025501d489b63cb,0x575bef71c4bdf2862e,0xe5cbb6ecfb7e4fa159,0x2fe8c78517cb7bb9e2,0xee7a6b67e4da29cfcf,0xeb2b2fee3a2b3cc3ad,0x6a5d5ff6d4f1e43e83,0xc8f2657c49b3e30792,0x3ca3239e7f7bd5fb63,0xd723ca0020824e1f58,0x3a7d60f2c2cf937497,0x5c5fb3e7ae47953389,0xf23cb024f1f583cc09,0xf39e717e576ae40c58,0x23782f5128ad21a3ac,0x4f6e5f9]) (by decide+kernel)
def stopd7_91:=stops 56 [0xee58f704a8b304a8b7,0xbf3dc21e08b1ee081,0x22c5f041412c7b822c,0x5e8209c97c082725f8,0x52a5e8214a97e43704,0x61f3045d87cc117e08,0x116e0817e5f8219c97,0xb9be09a15e09a17e0a,0xdf08783dc9f0878207,0xa5f8232997e081ee10,0x817e6f8231697e09f6,0x1be10f052823dc21e0,0x5f843c17c37c21e681,0x437c21e0011be11d04,0xcd13e10f045f843c10,0xbf0878027c23a3f843,0x164bf04fb72fc112e4,0xac045fac040bf3dc12,0x7c1050417e6fac045b,0xa5040bf3dc2820bf2,0x2080bf37c00205f9be,0x4d52fc002fc9f583f8,0xf04fbb2fc13ee4bf04,0x5b8212396e0828210d,0x20e996e087a6]
set_option maxHeartbeats 0 in
theorem stopl7_91:stopL7 stopd7_91:=stopg7 (stoph 250 758 [0x3013d00a3cb8344aed,0x3f42d4ddd34a12a810,0x131864798136f135f1,0xc27ea206057e3293f0,0x7f427f227f027ee27e,0xfc234fec4fc04fdcca,0xfe84fe44fe04fccb53,0xebc1ec412acae5e74,0xf4253c1ec812b027c4,0x9e27fe27fc13e2574f,0x424ca513ba03a76812,0x7f627f621dc27d427a,0x87789f589e985a8002,0x89ba89b001c3a80246,0x43c0f524a803d98256,0x6c221da21e27a95008,0x2a20f68095c26ec47a,0xa01894ff032980fe9,0xc4ddc4d882ea0209fe,0x80a028525481ed412b,0x49a83ce0876825589f,0x80a038a03095504fc8,0x83d899d3f31408329f,0x27e81288cea050a04,0x2c4fcc4aac436c327,0x450345030502c50185,0x2050384ab043c827b,0x4500001305040503c5,0x1c501450105008500,0x206e7aa0689bc05e75,0x33a81628242822281c,0xbcea0419d4111406,0xd0f47b604b103b504b,0x5050504c504443cc43,0xa5141604b033975054,0x735749fb098d093f07,0xf3141a14191418141,0xa141b1411134b12ad1,0x60a0e8a0e19d3f1140,0xa0a0a080a0f0a0d8a0,0x1c1421142033e6a0f8,0xcea0e99d423142214,0x9850944fc03ff4509,0xea0f84a989bc95cb5,0x37a0941b334fa02199,0x4424f5c2855be537b1,0x4f541e]) (by decide+kernel)
def stopd7_92:=stops 56 [0x8397e1a51dc10694b7,0x7738117e0858a5f820,0x9f0457820a79773811,0xf8209f0df340821be3,0xfc8045e82105f02105,0xd98045f82885e82885,0xf82085f82a45d98045,0x11bc0010433c002086,0x841bc0010837c1f600,0x400046ec80008df000,0xdf000a21ba0014437e,0x5237cc00046d980008,0x70008df000a91b6001,0x8480046b849c013e12,0xe5f82084f800508d70,0x87865f8234b97e0879,0x7e085865f8207297e0,0xf70b982087b820bb9,0x10df041010a6fac041,0x437c10414f9be081ca,0xdf0410a626f821878,0x37c1041a79be085861,0xdf041016a6f820bb84,0xc00821be08a6a10]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_92:stopL7 stopd7_92:=stopg7 (stoph 453 4986 [0x166774f5c50a0509c2,0xb44f58b63c8f2426f8,0x42852654211412154f,0x68ae542c142b0b1a85,0x17464fe017c8a170a1,0x421138d323d895f26,0x3cd1359f7ba878c955,0xf495607b8049f138e0,0x9f90a17894fc8326c,0x412804e3c0f382ea18,0x902508a1885255c1ee,0x595f3e5431143032a1,0x204b3139003cf33e25,0x4330012004708a206e,0x4510a1b0a1a8a1a15d,0x3865389dd861880238,0x34275e5c9ec875b06d,0x4381437142514223bd,0x43923a0faf1e4f682d,0x439e1e1b501a6c6a1d,0x40f403c3c3d3436a0d,0xbbd24c81e6412d04e4,0x8de70c9a07bd50e8a0,0x3079a04b5139203d12,0xaf3adc36a432a4f493,0x8782876284c28467a9,0x825b09c981e905dc32,0xc13f0143d0a49a03cd,0x43a14391437004c141,0x932a0399d43d143c1,0x3d332a1f89bfd43e07,0x75438143304b713940,0x7f27b65ff9e80e32a8,0x2b8098008e2b4cfbd7,0xc07aa6470904b91395,0x26e0f3a008e0974272,0xba8822866288000241,0x714440047144314422,0x5865589de01cc32093,0x7cebbb93dc1275c86d,0x4371445142514223be,0x60cad13bd0c3414381,0x85120511c3548bfd44,0x4e01e7812ec4e5c0f5,0x8924699efaede4f742,0xfa88c2872289628942,0x1b58288c1d706750f7,0x144c0dac1446039d74,0x39079f04bc139803d7,0xa8744f5d76727bc249,0x8451349e7aebe4f7c4,0xcc95c3d827ee51384f,0xe61a849d03d0025e89,0xf3aec36b432b84ef80,0xa280a27895098508ca,0x98a268a1e0a290a288,0xeae4f804a8a81e3ca2,0x5c5158515451349e3a,0x5f09cd01ec89513451,0xebc0dae0a49d83d082,0x9ca83eb19d458143d0,0x461f1c9f0849e03d10,0x9d7a1b5e28b2127a0f,0x3f7097228b66751684,0x8049f03d20a228a201,0x5812a288a27075f06d,0xfea0260a0e99d40714,0x7b94e6c2cf7333e650,0xf1bccce7c4b013fa0f,0x71fe687ef72a1f06e9,0x8517450fc51704fc03,0xf939628be134e67517,0xf25044e781c2451806,0xe26089ce8a1f0a3089,0x4851883cfcce3d319c,0x6414630cb11dbff53d,0x51983c1ccf9d46514,0x1a0519c013076ff3c4,0xd2fd946a3536751a45,0xe75ecf9a8d60ff3fec,0x46d3be60f28d818bd9,0xde6751b8cf9a73eecd,0xca8]) (by decide+kernel)
def stopd7_93:=stops 56 [0x1be1730410d7c0109f,0x44fac0410d758082,0x5f8222197e086b65f8,0x97e3f92fc117e08576,0x85f8012393efbd1fc,0xfdf7e3f891c213e247,0xd3084f801e993efc11,0x427c0074c9f7e18fe3,0x2941ca5f8ab45f0e98,0x14df0648fe0c9085f8,0xc14a0e5086f8294202,0x8405a9be0a50bb8437,0x7e0c917c192109f052,0x4d97ea81365daa04d9,0x4d97e0a104d9760a10,0x4d97e08b04d93e08b0,0x9b7e297fc01364ff00,0xbf04d8864bf7e38fe0,0x92fc136fc92fc136c8,0x26cbf04da22dc1364d,0xc0026cbf04dfc2fcd0,0x427c13610bf0009b27,0x69927d51a64bb04d8,0x1421832ed5060cbbe]
set_option maxHeartbeats 0 in
theorem stopl7_93:stopL7 stopd7_93:=stopg7 (stoph 237 2014 [0x2c8d49421bb273a167,0xcca380a0e99d106333,0x6751c851c4d5d250c6,0xd628c228c028e828e6,0x1c143f33a8de28da28,0xae928835651d4c7794,0xa28f228f028ee28ec6,0xff25ffa808e28f4220,0x273e17949ee41ede1,0x9f147b31cecfb9ca74,0x7c02fa2dfb9f510713,0xee7cd47f147e147d14,0x2dbeab74a3ffb6ee9b,0x6dcee87e617d850be8,0xa7d47d147c3250bf0b,0x9ec64ff0a400a3e19,0x36a57e2aa418a410a4,0x8a430a4296d484358f,0x4e6a440a3f8a3f0a43,0x521c5218af52285224,0x51f8573a9142910163,0xa468a461997e1f522c,0x3cce17e96ab9cea470,0x629242922465524052,0x900572df6dca928292,0xc00015cc6fadcf3c3c,0xa4b090f280c0052540,0x633c1e599a92e635c,0x6018096a9321406293,0x4a9ea934631c50181e,0xd5dba6e02bb7b5356a,0xf56a4d85ea4b8a4c96,0x480149d149c0052132,0x4a114a0149f2dd49e1,0x8cfd794a2004703021,0x98528452945290b752,0x4c335284529c528452,0x8cae9b1c65fd380]) (by decide+kernel)
def stopd7_94:=stops 56 [0x7f8060cbf045860c9f,0xdf9a3fbf2c7fe01832,0x32fcd060cbf0c1a22d,0xc18427c0060c9f0018,0xbf045aa27d50284bb0,0xc116a8bbe0a89fe0a8,0xa89be0a8bb045aa26,0x5590b1f6a843258fbe,0x5195cb1f62c95458fb,0x7f545be1f6695163ed,0x5f9a545faa445ba50c,0x5daa084f80544f8054,0xf9e5daa10c976a9286,0x6a9fa65dbf455176a9,0xfae5daac85daa7ea97,0x6a9fb25d8b255176a9,0xa545daa4459aa32b97,0x544d80545daaf85d9,0x1424faa084daa085d8,0x69452c5f8d74b17fc0,0x4df005097608b05093,0xfb0508d74b1f7c0142,0x2841c658]
set_option maxHeartbeats 0 in
theorem stopl7_94:stopL7 stopd7_94:=stopg7 (stoph 345 5288 [0x9d3b7363f632eb1c65,0x92b19487ff6322bb6e,0x3e2818004aed8d5bae,0x50f49b97cfcfa3e4ca,0x315daf1767bd5deda,0x85d1767947c6030103,0xc80600b2e87bc7c843,0x7c70b319406004c703,0xb92b7d8ca04095e7e4,0x14652c8f9067899015,0x2accc0e0c000bf8c9d,0xcf82b340c02fd67163,0x1d97c79f2e3accbfef,0xecf6ad63cfccbee4ad,0x97d31fb3cf2b49e8c6,0xc928c7a79fb6da9fbc,0x2030415db99be7be9,0xc712138679147ba043,0x3fd97db73cf247b798,0x55c5b1ee83a06531f6,0x4cb6ee9a402b8465f0,0xf42684264363cdb70f,0xbd9d79b1e50f240c00,0xc6be50fcbfbcff7119,0xf9e68f66bf76531f63,0x9cf8ca50299fed5e6b,0x3ff476328180f2579f,0xd9ee8791b7c594cded,0xe647bb0405715e79b7,0x74b6637a75f831940,0x21cf1324fab4b37494,0x124c7601918cb91ef0,0xb39ea593743e2b33e2,0x5920180743e2806036,0x5db9b6301801328573,0xd0a5cd11bd49430509,0x6e4d94102b24e729ce,0xd198300326c9226585,0x4fa9c5ed1a62]) (by decide+kernel)
def stopd7_95:=stops 56 [0xfdb2c7da51414258fb,0x6f87d9a050963ec142,0xa12ecd0284bb0509,0x9f0508426c002849b0,0xa58bf21f962fc117c0,0x96f86f822cd1637ccc,0x2c87e58df5858bf045,0x59637c116589b26f82,0xdf0459994b1be2c904,0x459605f9be08b5858,0x9f0458027c116689f,0x9616697efdd1ec116b,0x7f8161669be6632c5f,0x17e1072c5f998f8163,0xf853cb17738b17738b,0xd16086fb42c57b42c5,0x417c58417e5827c37c,0xb17e5a217b20b17a58,0x219e5a917660b17660,0xc016378192009f0058,0xb08378016106f83e,0x6f802d10dd9000b1ba,0xa91b66001636cc002c,0xbb962fc1ca58bf005,0x55a109f]
set_option maxHeartbeats 0 in
theorem stopl7_95:stopL7 stopd7_95:=stopg7 (stoph 323 5341 [0x4e692b4939cfcf4a73,0x590a44cc1057052592,0x80c56391f24ce53c85,0x83ea32b92887adce32,0x9cf9b3cf693e60af46,0x394021507d46b5bb1f,0xa26e893b3ef280cccb,0x9ed23f39f315679897,0x1b0ca07d9c8473967,0x734fbdf946da2b5c62,0x69a1b5c62280c01b05,0x215f316f66994ddfb4,0x4ac991f2801e85cc20,0x164a09deda610204fa,0x12b40f964d6509ffa4,0x98b0f9816eb15a4837,0x9d07e38d11907ece69,0x4a98b45fc505043e51,0x31835d6ef6af6d9e7b,0x576003c56435fbc86e,0x3b04fa54f357ecda43,0xd1e664deb3690d6e49,0x2b89fcdee16afb53ef,0x80e96da76103de9d48,0x194c6438583df05c0c,0x53764d98fe1fc0c009,0x18f1b1647bf0846969,0x9e4d58a6b24ad13b0c,0x5b3b4dd2a67ad51b24,0x5d2a67adadbbc70b0b,0x430725635fbc930f80,0x8ec4369558c97ed5db,0x62a6e95b3e6acd6e45,0xb51a6abeab26a9533d,0x8c514ae760fb5abd7d,0xb6b6d3b141f0454c97,0xc3f630f8445176b27b,0xb18e47fe9161bd0ca7,0x647c3332544]) (by decide+kernel)
def stopd7_96:=stops 56 [0x1ca5821be5820214df,0xc1016a6f85dcb0437c,0x585821be58202fcdf2,0x45fbf847f06dbf7cbf,0x41b65f8006d93e0db6,0x836c213e0db085f83f,0xe3f8f24213a007924e,0x4f8005893e9471fccc,0x897a0b133397a0b108,0x897a0b17f197a94705,0x1625e8005893a8b105,0x2c4213a0b1085e83f4,0x109f0014b27dfca3f8,0x1ca88bf1e7a22fc296,0x213eb1116eb11043dc,0x510437d1040429bed0,0x4410df441053e6f839,0x10437d1042989be30f,0x410df441069e6f8b0d,0x437d10405a9be1774,0xfe72fd622086b94d51,0x1071c897e7a71fc20e,0x1077f497e1070e197e,0xeb1fc20e109f23a8fe,0x3fbc7f7f68fef]
set_option maxHeartbeats 0 in
theorem stopl7_96:stopL7 stopd7_96:=stopg7 (stoph 255 5400 [0x98e1635139a167d632,0xf8807f2630cb5de6f,0xf7a13679a549bc59a5,0xd80d21b1f6cbf9ed23,0xe060c5bb6aca3f9fce,0x5b287b38d72060e008,0x800c80d7027ed80c81,0xc8009867a80c810941,0x50746ef38d74061000,0xa52fb1f1f2ffb37dcf,0xa4becbdba5ff539d5b,0x8f151556e905065355,0xdd156ee72e72861224,0xc28487a7dce52ce4a,0xfcf33dbcaffb50c18,0xea8acec9ee067e079d,0x1d3a4e80be099a1d27,0xf109a5068426689cf1,0x187d12b1e11c30cf2d,0x849b2110a339968664,0x4558969d26c438616c,0x6c3a7ab047a102679d,0x44dce9e3211e441099,0x97500e03b00f0880c8,0x2b079252f72218663f,0xe3475b5d459940581d,0x23a9099e24bc4699dc,0x7c91a4ae15c3aa8860,0x95d2bd76fd724fd74d,0x4220287d109bf6fdd4,0xe529a9c95e0]) (by decide+kernel)
def stopd7_97:=stops 56 [0x308fe9491fc58a109f,0x12ee72524bb9c109f1,0xf9ce2ee73fc4bb9c39,0xbb9cff72ee73fd4bb7,0xb38bb9c2612ee70b2c,0xe70aacbb9c6692ed16,0x29c7f0a78426e70426,0xd0bf681c32fdff23fa,0xfb445b97e25d1fc4ba,0x685fb445c97e601685,0x37d685fb424397e603,0xb42fda0aacbf1be8fe,0x7d6342fda02fcbf327,0x8427cd05dc9f340e52,0x12964fac3410df45d,0x13e0129e4f804a693e,0x1a197e1270847849c2,0x1488fe12714897e127,0x939fd4bf093bfecbf,0xa5f90d47f21a849cbf,0xa3f849c17e4f849cc9,0xc7f8008fefff1fdff,0xf123fc0]
set_option maxHeartbeats 0 in
theorem stopl7_97:stopL7 stopd7_97:=stopg7 (stoph 230 780 [0xdaa982a961243f26fd,0xa699aa9a77d1fb150c,0x8aa706c787c79bf72a,0x3bdce7eaa804af8aa7,0xaa0aa98955485544a6,0x555c5558555434dbaa,0x85e218c27d4e66cd8f,0x155015591558298e4a,0x5d155c3beaad86d55a,0x47f01fa735570363d5,0x91a83f557c36aaf09,0xdf558049b1eab08ab0,0x3e901e26819aac467,0xa29f2286025bc3a4b0,0xa8647b6a8622ac22ab,0x5d56515641563326c7,0xbe3e883e7003403861,0xf088b151f006807ce1,0x6615f756f8f9c27ca0,0x628120f9a100d027d5,0x717fd556703aa3e29f,0x56a156915680cb8156,0x3aad82feab581cddd1,0x83d9fccb90e47156c0,0x570156f156e156d006,0x4a07c1baae2232a77d,0xe3f47f44b4ccfd55c4,0xa93f091fa79a34e7b1,0x55c8f7be81f99aae47,0xa04094b5048d855cc,0x7a89f5028ceaba8aba,0x755d854bc1fa6a9703,0x40fac2aee2ac42aec4,0x3eb03ea0abc19f3a50,0x3e3ea09ca83eb83ea0,0xf557a139507d315793,0x9d2823d4f844fd4f84,0x1f60ca65f]) (by decide+kernel)
def stopd7_98:=stops 56 [0x18427e00a3fa2f47d,0xc27847c27c406108f1,0x72fcc7c26cc7c27c47,0x110e97e7a91fc48300,0xf2ee8fe24180497e24,0x8068ff00b1fc482109,0x88fe3bd084fc03c7f,0x98fe215084f92cc7f8,0x97f8043a5fc0547f80,0xc08bf2fc5e63fe0179,0x4bfc06072fcc0b80bf,0xb80bfc08c32ff0230,0x25fe046297e5051fca,0x26e5fc05c213f80a1,0xd1fc40264bf15b8fe2,0x5f0809b97c20213e12,0xd105f081a597c4ed10,0xc2b7105f0821e97c27,0x997c951105f0804c97,0x804297c12d105f0811,0xa6e3fc8084e88084f0,0x5391fc]
set_option maxHeartbeats 0 in
theorem stopl7_98:stopL7 stopd7_98:=stopg7 (stoph 327 5499 [0xb228c1b90761599143,0x103514228c2b64ab73,0x4f55fb34fbebb7be3a,0x90ae1d26fb25881f64,0xbeb8118127ede49d25,0x672b64b28dff65af5c,0x86ca1a725980ac8fbc,0x66c430f121f94fa021,0xee42b3ce5dfdff92a8,0x36a03dfc9b1edfae5f,0xf0df259c1f6c01acae,0xf006b07db088c13e3e,0xb9ff752f1f6c7a387d,0x9f1f680c4001ac4f92,0x4cba0297fd483bd3d,0x65d8472401cdde0dbd,0x4203581c2939d484fe,0x1ffa14901042febabe,0x23f4f3f9bbd8fe2bb3,0x57a9496afdb2f7b9e5,0x9e80ce6a1e3e7dfaf8,0x86b6c04f2ba6d9a3ff,0xd9135c03408879e997,0xbbc6e504d30684d209,0x465e85a9055c95e57b,0x6a615cc570140765de,0x31d8e1a8e1a1a19821,0x140ef213a18b75c8c,0xcc21db7d703b82ef1,0x1e77db20140ae1cd48,0x5de499f91d0e1bbe00,0xff2be35c6ebfae0a50,0x815c8b520bbedcfc87,0x10b95e7e0f803de488,0x887c085aa055780278,0xf48d7250d8ff7f5c88,0x86077a2205b32f42e,0xef44482330c2b64ba7,0xf1b84ae23de457f3b2,0xf77f7e4bd059f2f9cd,0x1aaaba89b1763ec2c6,0x130d490cc409c109c0,0xef8b4e5f397decb791,0x99434e6e35]) (by decide+kernel)
def stopd7_99:=stops 56 [0x37885ec4084f89fc7f,0x7a953885e94e6217a5,0xc7963fc4084e89fe21,0x81e597660213e2851f,0x5d98220976601325d9,0x2aa5d981409764ef30,0x6604d65d9814297661,0x2084d98084d9805a97,0xb93e0079e4fc2084fd,0x8e93e007864f8034,0xc9f000e527c4222f8,0x5810df0017727c00b,0x737c02c086780584f8,0x1e9be004fa4f801013,0x264df002b727c0082,0x2010a6f8009693e004,0xc00404dcde84209f00,0x1034b378013b441b,0x410f4de0027d106f,0x1009937800adc41bc,0x408ccde00951106f0,0x10085378004b441bc0,0xd84209e06e80106f00,0x10ac9f91109]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_99:stopL7 stopd7_99:=stopg7 (stoph 424 5557 [0xd39b0a55de48d4e1c3,0x6f48e927361a4d29b0,0xbef09a81e9c0d2b276,0x8d6649e46fd87a4dfa,0x3e211b1e1f5e937e,0x91013cf739f859c12d,0xc395b857909ae97f5e,0x6a96581b363cae415c,0x363c93d549beddaf4e,0xe60220c2f2a86a09af,0x5d9a78b35ddfd2f929,0xdce87d78fc009aa75,0x696b0bd6af5b3c54ab,0x83f09989a4168bc238,0x57fb76f89ac37dc4b4,0x6b8426b19cfefa2281,0x26c022288a888a042,0xf550dec27c4d93288b,0x17353e1feb3f999cc7,0x7f4d67da22cc69a691,0xd40fc41b67cc426c8c,0x2230222e2788999412,0xbd7761c5b7ece458d3,0xb9bafeb809e14fed96,0xe574e6bfb73fd49712,0x6c4447823330d6d809,0x2412a4ed3f1d8c9e2,0xc805d0ec70d03162d8,0x67897207e303171209,0x1d9199a16b6126b876,0xcd10b5c0ae80bbcd4a,0x88ec90d4c00500d0f0,0x77e2274796cd87af21,0x82700aa6c05003801e,0x846a686690edbeb977,0x177db4900a03bae007,0x4a9b9fa6531d201bca,0xdebbc6ebfae5de0b00,0x994dde56e7e44b895c,0x449f8a23e5720e5ad8,0x48013cae6cbbf64e0c,0x7c193f2d742acc09,0x6d35e5316c5c8d8089,0x7c4db0e66695f8f7e2,0xca66c7bbdb3e136844,0xdeed121124669841ed,0x221c8d4a3be531d1c3,0x5fbf11549bdedd3892,0x78e910d4e1bfde0091,0xfaeecf3e7038b75efe,0x676df27042700b691e,0x4b9055d4599285ada9,0xce1a9e16bc15d43c3c,0xf6efdfd71d941d241b,0xe0722462aec3e1cae0,0x3a4c366a8889106a80,0x376e]) (by decide+kernel)
def stopd7_100:=stops 56 [0xc97000bb25c002ec9f,0x566ec80031b3740143,0xd9ab20002ecdd90008,0x6ec80050f35640005,0x3927c014dc9f901230,0x88137374009fc9f005,0x24064dd00537886e80,0x8281374014e621ba02,0x2444dd00953886e808,0x29f374009fe21ba022,0xf2c9f06b80886e8088,0x8824f980009937c00,0x4293e62113e6291360,0xf2cdb300016a6f801,0x44136cc0004c9b6600,0xa04db27798006d9800,0x4226cc004aa9b66000,0x4d66d980028536cc,0x16a6d988c00db30,0x970095727c00d549f3,0x46c970011b27c00b5c,0x1ba46d801aad236c00,0x5e91a6012af48db010,0xba4698008dd236c00b,0x5493e0b30148db0011,0x802d293e0203a4f804,0x2c084f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_100:stopL7 stopd7_100:=stopg7 (stoph 429 5639 [0x84490448823a5048bb,0x7f2771b83c79099354,0x6ec77be8c4e950ab53,0xbe7094ea469277be74,0x9337ce8f7fe3689285,0x733928930892842ece,0x1dfc9d9d283b72f8a3,0xdd9d2a07d517ae0ba3,0x4074bb88eb75ff83e8,0xd90702ecc872b79b35,0x9d9173b1e8264e960,0xd0255240338de6c050,0x3652b782365229d82a,0x852019c492b0e52d58,0x17830ab3a5836d466b,0xedf1b0eec3e6a80bf9,0x9e002464dcfd27a70,0x5364ec935ebfe3b8d8,0x901378e8f853cbfca5,0xda53d3ddee29d26d1f,0xf0b5f0aec031603182,0x18c89eb39ddee47920,0xcfd368ffa369bd9364,0x381782483c04f0abcd,0x78fcc06244fc44df08,0xfacc8449740d809e15,0x4ee579b8a1013cae91,0x909b3a600e02b04e89,0x17815be57895d617ea,0x5e6aa05ab866e06eb8,0x80ac166474c9f405e9,0x5b02f84f8838bf2af4,0xaa116492ea0fce0274,0x153d1d961d341bd41a,0x9b26c55d2490784faf,0x6b89be115c7455e9ea,0x36af7eb911d0399b82,0x809e574e6fc700881,0xbfbfb0f6cbc9e26ca3,0x600e20e6aa055c7e62,0x897607e82bd3e5777c,0xd39f55b4518bf32c91,0x1272dc8efa4fc4e02b,0x6e4f2da3f49a9bedf9,0x4ba89c209c0063427b,0x9063627bfdde4f2865,0x50c9ea96d1fa801104,0xb47ec04e20a7e26e92,0x1fb424f29b2b80229b,0x289c609c42f64a496d,0x2e601103a4f80ba03e,0x67952ad4916d1fb849,0x1fbcafc7ec3d3eef95,0x3c05c3eb018e16e05e,0x63a7b5daa431c0a4ef,0x903b3a0a61670170]) (by decide+kernel)
def stopd7_101:=stops 56 [0xfc23a4132fc23a109f,0xf97e3a31fc23a3a32,0x8e97e11d81097e11d8,0x8e9904bf2868fe50d0,0x86fee085dee5810fb0,0x612fd6066cbf580cd0,0x7eb0d0a5f85847f581,0xbbdc3fee585fac34d9,0x5fac0fc977b87bdcb0,0xb084f8844213eb0632,0xe2bb084f910c213e35,0x213a1c9084e8594213,0x30c213e257084b86ec,0x4fac04293e0c3084b8,0x1084d8aa4213eb01ca,0xe519084f996c21364e,0x212e287084fc08c212,0x97c213a65d084f0a1c,0x4fc094212e661084e9,0x2ee4f8c5c212e31708,0xeb016a4f8abc213eb0,0x213e369084f946c213,0xa4213a8ab084fc09c,4]
set_option maxHeartbeats 0 in
theorem stopl7_101:stopL7 stopd7_101:=stopg7 (stoph 256 1253 [0x6b2f0ae30543441459,0x6055dc4f3f55c733ee,0x170cfcd42413575001,0x45738016055dc54a05,0x42cc2675980597c575,0xcc809d02cc62cbe2cc,0x1576f89d02cca09d02,0xcc2b9e2a54282c10f0,0x9a6897099bbeacce2c,0x994599057404a82e26,0x52d4cf77d284426385,0x60016053d053cc55d0,0x5974574459a054ac50,0xc8a0a8692ee0fe07b,0x350b3499ea960a5a8a,0x27fe8a1208298ae90b,0x54b4506801c055d4b5,0x166b16603d5090574c,0x885984ced8c4ec1661,0xde51293313b413b059,0x51781c0054c08d45d1,0x1364134e0e0a6754c4,0x102a642a32290828be,0x2cda2a3229082cd80e,0xd66f098009d033acdc,0x2ce02a6628c00e1837,0x518454b84face20fe2,0x83cfc3a7c34d454d0,0xc619c03b54d451883d,0x53723519076a9b16a8,0x779d538146515cbaed,0x6a330791193c1c3a80,0xcc8d6720ea11daa724,0x340ed53a2d519c4f59,0xa9e1aa8d227aa765aa,0x3329880829003809ce,0x41484f54f4b546a131,0xd29d167616752d59d0,0x24fa2a7c28d62a5e0f,0xca56a00b020a62cee,0xb8c59e054fc51b04b8,0x44150016059e44b904,0x2aa00a36893f1df485,0x7de33aa8228dc2b9cd,0x9cf3a8e013022b0064,0x67cea388ac19]) (by decide+kernel)
def stopd7_102:=stops 24 [0xfac0cd8437e056109d,0x37c2c2109f58161086,0x9f5869b086fac34284,0x8213fb960437cd3610,0xdbdc109bdcb021b7b,0x86f87e42136b03f21,0x21beb01ee10df58319,0xd6d1d25fc0b47f58d0,0x8198ff0311fe05e3f8,0x10391fe06e3fc0d47f]
set_option maxHeartbeats 0 in
theorem stopl7_102:stopL7 stopd7_102:=stopg7 (stoph 105 1263 [0xce02cf609e42cf4167,0x209e42b9e2cf809e42,0x8628ea130412a940fa,0xc3aeacfc2cfa19ba2a,0x6602c0ae819acf22ce,0x459bccaa9a2a8828ec,0x744575059e4016059c,0x51b167f1d59f059ec5,0xd00581545147716801,0xd4574857545738cd65,0x16771d260c1fc80f13,0x811546151b14781473,0x165d15d30070168216,0xc51e45a10b56831053,0x12a00702d51d04f551,0xe2d0c2d0a67cd65d1,0x8033ab8a2d062cfe2d,0xcdfaaed4d47a168416,0x5f692fa6db8ff6e9]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++(stopd7_1++stopd7_2))++(stopd7_3++(stopd7_4++stopd7_5)))++((stopd7_6++(stopd7_7++stopd7_8))++(stopd7_9++(stopd7_10++stopd7_11))))++(((stopd7_12++(stopd7_13++stopd7_14))++(stopd7_15++(stopd7_16++stopd7_17)))++((stopd7_18++(stopd7_19++stopd7_20))++((stopd7_21++stopd7_22)++(stopd7_23++stopd7_24)))))++((((stopd7_25++(stopd7_26++stopd7_27))++(stopd7_28++(stopd7_29++stopd7_30)))++((stopd7_31++(stopd7_32++stopd7_33))++((stopd7_34++stopd7_35)++(stopd7_36++stopd7_37))))++(((stopd7_38++(stopd7_39++stopd7_40))++(stopd7_41++(stopd7_42++stopd7_43)))++((stopd7_44++(stopd7_45++stopd7_46))++((stopd7_47++stopd7_48)++(stopd7_49++stopd7_50))))))++(((((stopd7_51++(stopd7_52++stopd7_53))++(stopd7_54++(stopd7_55++stopd7_56)))++((stopd7_57++(stopd7_58++stopd7_59))++((stopd7_60++stopd7_61)++(stopd7_62++stopd7_63))))++(((stopd7_64++(stopd7_65++stopd7_66))++(stopd7_67++(stopd7_68++stopd7_69)))++((stopd7_70++(stopd7_71++stopd7_72))++((stopd7_73++stopd7_74)++(stopd7_75++stopd7_76)))))++((((stopd7_77++(stopd7_78++stopd7_79))++(stopd7_80++(stopd7_81++stopd7_82)))++((stopd7_83++(stopd7_84++stopd7_85))++((stopd7_86++stopd7_87)++(stopd7_88++stopd7_89))))++(((stopd7_90++(stopd7_91++stopd7_92))++(stopd7_93++(stopd7_94++stopd7_95)))++((stopd7_96++(stopd7_97++stopd7_98))++((stopd7_99++stopd7_100)++(stopd7_101++stopd7_102)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA stopl7_3 (LA stopl7_4 stopl7_5))) (LA (LA stopl7_6 (LA stopl7_7 stopl7_8)) (LA stopl7_9 (LA stopl7_10 stopl7_11)))) (LA (LA (LA stopl7_12 (LA stopl7_13 stopl7_14)) (LA stopl7_15 (LA stopl7_16 stopl7_17))) (LA (LA stopl7_18 (LA stopl7_19 stopl7_20)) (LA (LA stopl7_21 stopl7_22) (LA stopl7_23 stopl7_24))))) (LA (LA (LA (LA stopl7_25 (LA stopl7_26 stopl7_27)) (LA stopl7_28 (LA stopl7_29 stopl7_30))) (LA (LA stopl7_31 (LA stopl7_32 stopl7_33)) (LA (LA stopl7_34 stopl7_35) (LA stopl7_36 stopl7_37)))) (LA (LA (LA stopl7_38 (LA stopl7_39 stopl7_40)) (LA stopl7_41 (LA stopl7_42 stopl7_43))) (LA (LA stopl7_44 (LA stopl7_45 stopl7_46)) (LA (LA stopl7_47 stopl7_48) (LA stopl7_49 stopl7_50)))))) (LA (LA (LA (LA (LA stopl7_51 (LA stopl7_52 stopl7_53)) (LA stopl7_54 (LA stopl7_55 stopl7_56))) (LA (LA stopl7_57 (LA stopl7_58 stopl7_59)) (LA (LA stopl7_60 stopl7_61) (LA stopl7_62 stopl7_63)))) (LA (LA (LA stopl7_64 (LA stopl7_65 stopl7_66)) (LA stopl7_67 (LA stopl7_68 stopl7_69))) (LA (LA stopl7_70 (LA stopl7_71 stopl7_72)) (LA (LA stopl7_73 stopl7_74) (LA stopl7_75 stopl7_76))))) (LA (LA (LA (LA stopl7_77 (LA stopl7_78 stopl7_79)) (LA stopl7_80 (LA stopl7_81 stopl7_82))) (LA (LA stopl7_83 (LA stopl7_84 stopl7_85)) (LA (LA stopl7_86 stopl7_87) (LA stopl7_88 stopl7_89)))) (LA (LA (LA stopl7_90 (LA stopl7_91 stopl7_92)) (LA stopl7_93 (LA stopl7_94 stopl7_95))) (LA (LA stopl7_96 (LA stopl7_97 stopl7_98)) (LA (LA stopl7_99 stopl7_100) (LA stopl7_101 stopl7_102)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:5736=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 147 147 5736 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=5736) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 56 [0xe2131fc2e23f8e147f,0xef8785e99cc7f4728f,0xe01225eaef05e92f05,0xdbc17fe0617e7bc17f,0x97c17e0bc17fe0a17e,0xf05ff8445ff82c5f82,0xf04f80f05ff8bc5f9a,0x8ffe019a5ff8084f80,0xd1fc32a3f84cc7f1ff,0x58be7438be1c48fe17,0xe8bd24e8bd74f0bd75,0x2fcf3a2fdd0244bd5c,0x2fdd142fdb3a2fdd0c,0xf7458bf052ba2fc13a,0xf7578bf34e8bf7488b,0xf74109f00e89f00e8b,0xc28fe3df1fdd0334b,0x63311fc4ca3f91547f,0x605697e4bb17fd9e17,7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 645 147 [0x9bad52c8eb0c93d443,0x592a6e515b586423a8,0x38aa5af24200782537,0x21eb24fa8e472687ae,0x59088ea26887ac93ea,0x93ea418eb11d48d10f,0x191a3a87e96a2e869c,0xcb29f676dee687e91a,0xae6776ccdd883274c5,0x2638c7583240c8d95c,0x5013eab535e80345d1,0xf2402806db866887c0,0xfa7b7555900a016450,0xdb47c05003e59a1a78,0xd59e30602803aa0655,0xd396a4619032165cc,0x8301407cc0280898b5,0x5636c1a2625acef2dd,0x5d3140692c9eec9391,0x9462ec53ec49597b16,0xcec00f3e8a3080a010,0xb526c8d9536603678e,0x16b24d58e45d9270fa,0x12f92a5926a12f812c,0x59472111c90eb21111,0x1111111154cb1f628f,0x6b2f89a2226d8bfef9,0x10656c22de4688812c,0x4625cc02105acbd8bd,0x83e4ac801a228432f9,0xdc5ac8444be25f897c,0x3f45d8328ce3246c9c,0x622f90a969ac422222,0xdbd2494642418a3b50,0x65b4b14645f62d1e3b,0x134b2426193b3f6a0d,0x351ba68ff4de95a45f,0xdac3678b27eff588bf,0x165191640cbd9d31b1,0x679b74677f2c425fdb,0x13f68ac5f194d51adb,0x801a0eb26668cd59d3,0x56e21f0f190630c498,0x41f20e5f200680f91a,0xb2f97ecb5b9072c472,0x178be94e3e1cb18f92,0x5686decbe6e66dad92,0x86e21f8838c6799633,0xe5a3347626f2dede58,0xab7f62338a312f9464,0xead920e45f077ad29b,0x7ec52d89bc0001def6,0x11fc9e4ff3b22f9386,0x14f6c0c595b5b796c9,0x5534626d7b3762fe1b,0x6fcd9257b3bb2ac918,0x8be251a346d19a9b6a,0x38f00f824fa886deec,0xdc03e0dd52c947fba4,0xdd5de11112fc401a0b,0x9403b0a3fb25472197,0xdc03b0dc9520d1fee1,0xe48452226e200d1ecb,0x8595d61914bd8ed0,0x145240210d4400]) (by decide+kernel)
def stopd8_1:=stops 56 [0xec30bbec70bf5dd8bf,0x5d8bf41d8bbec50bb,0x222ffb162fc14bd8bf,0x762ffb5e2fcd762ffb,0xcd2ffb0427c07627c0,0xfe381565f8e347fec0,0xe2091fc7100cbf0558,0x6a11fc1463f8e05197,0x6b1fc7aa3f8e1ea97e,0xe145f07ec7f0b78fe1,0x21c5fbc1c5de81c5d8,0xe17eb8717e3815a5f9,0x5f9e1c5f8204717638,0x5fc01c5d8c1c5d8c1c,0x5d941c5d941c5fb61c,0x5f821c5f8eb85da01c,0xe39117e38b17e0a51c,0xe00717e3af17e68717,0xe06697e38213e00713,0x402e25f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 773 449 [0x64ad14cd152b270ca3,0xdc8bd56aa64e1eb149,0x3e3dc85249a3c03e0b,0x85ee222295349ea540,0x1d86e5751e4758a01d,0x4dc401a3d9735f82c0,0x96c5b7e5c84524d988,0x8ce5b319a3b3bcc621,0xc658db16b2ab66fd56,0xd92a929a26e99aea30,0x925c8a01d192b44df,0x4920c7d9e34e65403a,0x2490b16832a92e25f6,0x6d91b14068cd2da8b1,0x5337baac568a4ad2ac,0x2afd3e234b6c92,0x7233befd3d3cdb2261,0xc2586c5dfce6c95865,0x71b3a79b9a64a6625a,0x6dfab4cb2565ad45b3,0x5e927d4432c97ba7a4,0x8601f051e49908b6dc,0x7c472cc551c8b7dc5e,0x9888807c7a42222680,0x6f370e7d14c7201f04,0x7887dd64180761478a,0x8076675f92a9a367b,0x8eee3af24222004069,0x6ff764ad24c803b3d2,0x53600e8e46e4a80760,0x88880760fb90e40003,0xdee5690a64392c8888,0xd11aeb6b21112ac668,0x222223945d8f333676,0x91aac44936b8ac4222,0x1926ac4c32d5c325b5,0x1a5742d455bb8b597a,0x57ae1f4324c8a423e9,0x783d64690fb9234931,0xc53100f85ec459ad90,0x403e0845937e600f84,0x807c1264e1bdc49cef,0x453b1007c2b5f9befe,0x222220040fd992e748,0x1100ec192daf202084,0x1d9f5ad9e7803b132,0xbee692dd3df7a01d82,0xcbee8c7bdf3e807615,0xc5ec16200eccd7f5f4,0x406d566a7803b1d234,0x8a656db590bc422200,0x724717211c6c46f088,0x471a7c2265f17a6af1,0x4fc5bf3b975ca98fc6,0xc2e6fc82e237893ec9,0xb5fb75b136d6dcc25d,0xd0da3b3962f72a0d5d,0x6d1663aca19a33567a,0xc6944688de7e980741,0x4c5eeb1adf64af1135,0x873ed7e53f100e84a2,0x290cfd36ffa88403a0,0x4fc5e7199ca9b9cae3,0x1cebf007412fc50f1,0xc7593b2e670d15ac31,0x9fb7e2697b24c85322,0x86e29f8adecaa7177b,0xe4e29f8b52367cd2d8,0x398888e2838b6e3178,0xb8b0e114c58b3869ad,0x266714fceae9fd2623,0xb1546223f88a7e2bfb,0xf3b9e393c9360ce5a0,0x7e70f1cbc7771fdc82,0x97dc65764d2e383886,0x5711fc4af127bdfddf,0xde1beb10cffeb109c4,0x556acc4371b5b6f6e8,0xe699032d662c32da9b,0xc0c4e764daece7cf77,0x319f9963ecb19834c6,0xc4d6e4dce54fbeefc9,0xeb4e23eed96b29fce6,0x8a7d643a97a1]) (by decide+kernel)
def stopd8_2:=stops 56 [0xcc97e21b1fc8086cbf,0xbf04b8fe097205f901,0xc8bf2040d2fc802ac,0x3b63f876c817ec87f2,0x125f83847f200e12fc,0xfc809bcbf0448fe401,0x4da5f87f47f0fe902,0x2fc80a3cbf1368fe4,0x2fc9102fc83c2ff41,0xbf0ce902fc81c2fd71,0x30bf040902fc80244,0x254bf6c40bf8040bf2,0xbf0a2902fc8142fc80,0xc80354bf2170bf4040,0xc8162fc1102dc1102f,0xc87c2fcd102fc8222d,0x7e902fc01027c0102f,0x334bf20109f2010bf0,0xdc7f1318fe5231fc80,0x2b17f03b1fc1da3fa3,26]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 909 811 [0x41eb21b7a9063eedeb,0x3e3d8db2d47deb54b2,0x6d8a57c75ecd1b4840,0x4533e00f80fdbc7844,0x6235fab98e46f7e4c4,0xad9088a93c6888fb1b,0x7e401d03eed28a1c3b,0xdb00e82f643aca4b13,0xa22cc199b4062e5317,0x2c316fc85bf1119a19,0x1d042b87109b88eb2,0x937e42a900941462ac,0xb64222222222225e25,0x56c04a32d19ab7b8f5,0xdb2e9dc4201d020040,0x1c5691be7dea1fc871,0xe826fe3311bc7b6aea,0xb9f11b623ec48de200,0x4736e932bb6de98b1e,0xc4300e8c88e7c03a04,0x90c79f280744726ffd,0x7eb6df80947b2cdb1c,0x41091624d69adb47ca,0xc82e2f66e51f0ed809,0x7b6dfdf6c0c0250ac7,0x8888db218ffb201283,0xe8c447183c23ec6d88,0xb1112a5ad6fb310ab6,0xd370b46fad6fa4ec8e,0xc62178d4e1f656c473,0xb5ae6d7ab10db48c53,0x590ebf583f62222aa4,0xaae5b5fede8034076f,0xbb8e508fbafceee20f,0x803410c76c33db9390,0xc3ebfc56c917c0041e,0xf088d2a595eebf24fa,0x8deebfaad6236cb27e,0xbc9c84012095217722,0xff5db24ef7a00d019f,0x1e21124c69913270fc,0xd626d4a7e111b656ca,0xeb4a9e3d7803e3d90d,0x3de909cfdec03e0502,0x86da4455f2c56f7b9f,0x96be0d92cf8ffe41b8,0x25cf1a220209ec9524,0xdb1545dc85a887e3ef,0x121fb264f247d8bb90,0xba3bc68a2bc52877b1,0x6c85ab031bf7f267f7,0xe357924ef64369a7c3,0xf261c22ee436c444a6,0xe2152cac7f65175a70,0xea5f17f2f116bd6ce3,0xade403a1bf99792fe2,0x89e247952938a5e34f,0xf97b98b5f267745f88,0xe77110a54a03456f75,0x52b951e55b8bfaf95e,0xd20e9af926e4d7942e,0xc6371bfc70764c6e6f,0x7125c4df13bc5c7173,0x76b6db587e3101c445,0xd9332c674d05846835,0x7408888f511638c7,0x87d8911c74f137e7df,0xa1794fe2c7a88aa6d8,0x72a62718bd9b682f2b,0x1dc5dcfb0074155c59,0xadc7c09b17ae6fc05b,0xbb296750dca877b5b7,0x4b74621b89be012838,0x7ad813808a6682d59b,0x78b7e37790ae0134a2,0xf12961d0c3ec94e231,0xeeb604e8a58e2eb687,0x977e5bf17dd9443868,0x6684c55f97beecec75,0x3adbb0278637885133,0xa5f956e58f93d7ae60,0x7e6df1efd9467941e1,0xff1094bc577163c4af,0x6373611f4c40711bc4,0xa3ac7d9733c6b2d79b,0x15b138b920e00e0aab,0x8db00e022cee27d983,0x19bd1ce0e3abb29470,0x4224d8a3673ac919ab,0x9f1a5eefccb1a62ce,0x5bb97be62f998e67f8,0x1bd94a392de55faafe,0x63c5d700701dfc80f2,0xa694d9dbd3119c4ff1,0xbdf93bfb21b6a596b3,0x2c07ae69eb261d5976,0x803e084aefad52c901,0xdebf54b249770fdedb,0xef187f21bb9403a085,0xdf91bc7775487df26e,0xb089b8aa42193b9164,0x3acc36a19244444449,0x11a4]) (by decide+kernel)
def stopd8_3:=stops 56 [0xac70bf5d58bf7958bf,0x562fe0562feb0244bf,0x8bf2958bfac0952fdb,0x89f0558b7ad70bf415,0x7eb042fc1fb58bf015,0xc2132fc30a2fab042,0x7a19417ef87d7c18bd,0x5325fa81f540fe1941,0x2fc1e63f83cc317e18,0x3322fc3111cbf0c0a3,0x2fc30704bf100862fc,0x182b65f820c7f0c083,0x852fc3d63f87ac317e,0x7e1860a5f82147f0c0,0x7e48317e19e17fa031,0x86385fae0c5f860569,0xc5f8604897e19d0c5f,0x860a997e78317e0810,0xb60c5fc00c5f86185f,0x4317e18a17e1812a5f,81]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1019 1251 [0x13f81c27f9acb50d3,0x93431408d69c501050,0xdff0a066b5fc3e2731,0x8a0c0a0a0a082a0091,0x14243450835e450713,0xf0f89ce64314280048,0x86828602859ac05a27,0x4441440143cd628702,0xc48a2427efb84e8351,0x1450d6277190104144,0xc9bec5170516131454,0x5163d8fc5181513bc,0x414705451b051a0519,0x26290028f891478147,0xf148c148813c0c8a42,0x9e264df735e8a485b5,0x94148800484fbef9b8,0x4713c83a149c149814,0x52b052a12294868a50,0x146413ccb452d052c0,0x6452f22b69bf7714b8,0x20a600a001627f1def,0x902890a8a160a080a6,0x28b829a829a0299829,0x7029482928291828d0,0x29c829c029b829b029,0x3deb29df7e29d829d0,0x414044f79ddf89ec65,0x4e0149814701430141,0xa7a0a720a7809ee671,0x9d11f389f06453e338,0xc996aba00e014fcce2,0xa3a0a1a0a0c777c27,0xa820a806758a760a4e,0xa88559c2a182a1168,0x920a900a8e0a8c0a8a,0xa9a0a980a960a940a,0xa40aa20aa00a9e0a9c,0x43d0f5db80b40aa60a,0xd62a002ab02aa89c55,0x6815641560155c0168,0x157815741570156c15,0x158815841580157c,0x159815941590158c15,0xac15a815a415a0159c,0xde6b15b815b415b015,0xae60ae40ae20ae00a,0xf00aee0aec0aea0ae8,0xaf80af60af40af20a,0xf4bac36f8afc178afa,0x8135801e0b002715fc,0xc282c202c182c11ac5,0x2d02a082c382c302,0xc602c582c502c482c4,0x82c802c782c702c682,0xca82ca02c982c902c8,0x82cc82cc02cb82cb02,0xce82ce02cd82cd02a0,0x2d082d002cf82cf02,0xd302d282d202d182d1,0x82d502d482d402d382,0xd782d702d682d602d5,0xb20d16c4545b003d62,0x6d816d416d016ccd45,0x5b905b805b70301681,0x2de82de02dd9ac5ba0,0x102e082e002df82df0,0x2e302e282e202e182e,0x582e502e482e402e38,0x2e782e702e682e602e,0xa02e982e902e882e80,0x2eb801d82eb02ea82e,0x82c40517642f1760d6,0x2ee09176c1768562c4,0xb82a102ef82ef02ee8,0xf015777a2ed02c502a,0xbc60bc400760bc2262,0x179400486f978bc80,0x2aee00ec0fd1508012,0x84c5e905e805e705e6,0xec15cc04805eb1517a,0xbde0bdc0bda26ac5,0x3158be400760be20be,0x5e2fb02fa82fa1ac5f,0xab3803b05431be2fb8,0xc58c058b055905583d,0x2fd098bf20bf055dca,0xe82a1801d82fe02fd8,0x24030002ff82ff02f,0x30102fc02c6830085e,0x18146fc6040bc60312,0x906080607358c0c2b,0x8837c04a060a05f606,0xab6162ad02aa0df8a,0xc00bb60b1e0afe0b1c,0x860b0bd58c040bf20b,0x60e060d060c15ee57f,0x2061106100544060f0,0x585e9a4590055c061,0xc6142bf184cb601d03,0xc03a005b061606150b,0xdf978c3000240c2e37,0x360c342bd630c80250,0x55d13e7c5451bedf8c,0xd348b240b220abc47c,0x818781874b630e0acb,0x8841880187c1514012,0xb260abe37c03a1bf1,0x817abdcaff0bf40bb8,0xc4a0c480c460c440c3,0x3140180740c4e0c4c0,0xf72bfc31502f583148,0x6e3158a807417b7ea,0x17831705e31696e316,0x31983190318831803,0x1c031b831b031a831a,0x831e031d831d031c83,0xefdbe31f831f031e,0x6430642064115eb19,0x54efc54606450bc644,0x160016501584158015,0x15183017ec17841654,0x32382a303230ac622,0x547064a06491be324,0x4b0646061d060d0596,0x4e064d05470bc64c06,0xc6511bfac650064f06,0x2a832a032985e3291a,0x300b2e0a920a9077e3,0x8c460c3c0c260c1c0b,0x65806570548065615,0x2e0ee32d9ac65a0659,0xbe0cbc0a9277e32e83,0xcc60cc40cc20cc00c,0xc82b11df8cca178cc8,0xcc0cac2a30782fe02c,0xacf557c18cd00cce0c,0x6335833505e3349ad2,0xcda0633609ab1d5570,0xcde6b5557ef758cdc0,0x9cc19c819c46f8ce00,0x19dc19d819d419d01,0xf401a03d6df19e419e,0xa1eb19ec19e80fdb2f,0xdc5533587d7f4eab77,0xbc67f067e067d067c2,0xa358d0437c68106800,0xfcfe9d55ef401a005,0x53831a141a101a0cb7,0xa242f1a201a1c1a185,0xa0b341468a1554f831,0xb868d068c068b158b7,0x85e3471900f818b454,0x73e2a5034883480347,0xf16f8166c15bc158cf,0x32d8d282b1a4c1a482,0xbfd634a85eac54a005,0x9069806970696003e2,0x69d069c069b069a069,0x8000486f8d3e6469e0,0x1a901a8c1a881a841a,0x1aa01a9c1a981a942f,0x835502df82ce051aa4,0x560ad368f0bec7a355,0x601f0357035682f583,0x9637c6b006af2bf2fd,0xb8000d02b21e807c0a,0x3170aaa3c2e002ce82,0xd640d6217d7e2a586e,0xe0d6c0d6a0d680d660,0x4167828d720d700d6,0x954385e61580766b17,0x85e35d1af22eb83178,0xd06bc3234b001d835d,0xfef45c2057106be06b,0x8360035f801d83f4d4,0xe362036185e3610360,0xc04806c6001206c51b,0x6ca06c906c806c70b,0xd83660953b85c306cb,0xcd0bc6af158be45a01,0x167c15c815942b7c6,0x9a9bdee2f39eab171,0xa5c57900ecefd7e318,0xd006cf06ce2bf1aa81,0x46d406d306d206d106,0x6d606d5158b8a0b401,0x1b602f18c453386d70,0x1be36d836d036c99]) (by decide+kernel)
def stopd8_4:=stops 56 [0x354bf0d70bf4018bf,0x862fc1062bc1062fc3,0x8bf0c58af0c58bf052,0xfc31a18bf3418bf0c8,0x7c0062fc35e2fc37c2,0xc10bf07e862fc0062,0x8a2fc30334bf0c109f,0xfe113145f869c7f0d3,0x2c8a2fc51628bf0898,0xfb0517f307f9828bf1,0x7a3fec17f60ffb0513,0x7417fa0a27fa0a2fe0,0xbc145fe8145f8a705f,0x8517e0ad145f92145f,0x7e281225f8674517eb,0x53145f9e145f820451,0x517f00517e30517e1,0x85fa0145f8514517e5,0x5e08517e0d5145f8ab,0x58515e0851]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1231 1356 [0xe17a01788171816842,0x6de06dd06dc06321b4,0x6e006df06bf0698028,0x6e406e30bc6e206e10,0x6e80bc6e706e606e50,0xd06ec06eb06ea06e90,0xd20bc60b8e0b44146e,0xd800d320c662ad9f0b,0x8c26f8de00dde0ddc0,0xf10286341b3e172016,0x9858acc0144646f206,0xb02e2e482d902d202b,0xc6a3bab2f6ff13e17,0x8379832f03268a8c6c,0xf8d061633e1acb2302,0x359034d0357837a15,0xe5e36703660360835e,0x6f806f706f606f51b,0xfd06fc06fb06fa06f9,0x15580a6fc6ff06fe06,0x5dd05a5058105670b,0x6150bc60305fd05e5,0x57064b064706250624,0x66c066b0700066606,0x7a0672067107020701,0x7040703068a068606,0xb1069b068f07060705,0x6ee06df06da06b306,0x7003a06f706f606f1,0x70b070a0709070807,0xa0bd3b45ca0574070c,0x50bc70d2bf197c5403,0xe00240e1c37c03a06f,0xe240e220e2000b60e1,0x57507141be3898df8,0x4660156cfb13eb45cb,0x78dee0dec0d9e0d7a6,0x20e300e2e0e2c0e2a1,0xe380e360e3400b60e3,0x8f0df8dee0dec0e3a0,0x568323908390038f83,0xbc61005fe05de05a60,0x6902dc03a065806480,0x206ef06e006db06b40,0xfcbc04a0723072206f,0xfc725072415eb18646,0x5d88f8ad227cb7dbfa,0x371597a691730169c1,0xaf20250330832716c6,0x13e43938393035a85e,0xb305a80577056a00a3,0x56dfc4f85ed05cd05,0x6161b3e1ca81ca41ca,0x196418e418e0189854,0xf60ce62b0a01341988,0xd380e5a0e580e560c,0x440e160e5c0dc20d6c,0x78b9c0b5210e5e178e,0x3028732158e620e601,0x737073607350734073,0xa70b9e0b5410e7037c,0x918386014324831d0d,0xcec1ce8565e39c85e3,0x15f8e7a6b01a81cf01,0x3a7c9be3a0039f839f,0xba00b560af007c56b1,0xa8ae31d831385e99b8,0x3a08df1adc19d00a01,0x5ac0579056c00a432,0xb4ec5785ee05d105b4,0x60cb40ca02befc63c1,0xe842bd7919006f8cc,0x8e880e865b8d080cfa,0x3718368836183a295f,0x38a837c83a305e3780,0x323a403a3839c83998,0x82d682bd0ec56d00a5,0x82f789e2ef82e902da,0x3e2ad9f0c22629c2ff,0x48331832d1df8c7a0c,0x67e074b074a2df23a,0xb806ab06a006910685,0x9e0e9c0e9a0e9837c6,0xda40da00d880d7c0e,0x2c0df40df00ea20ea0,0x700e900e8e0e4c0e,0xa9037d802e8d970ba6,0xc6511be01c001c05e3,0xd8f0ba80b5c647530b,0x6fd32ae38c940c7c2a,0x807470741072f07170,0xa83aa11c64a0038074,0xcf7e3a403a383ab03a,0xd816bc15ec15b80298,0x313e180017c0175416,0xc7e0c40676c38612,0xf01b4c1ae41a84c807,0x1d5c1c9c1c601bf81b,0xb85d6057c3bf1d602f,0xcb91bfc1b5055afec4,0x3ad83ad000783ac89,0x58ebc479f1d74d63ae,0x91d8434760151d7c0f,0x323b283b203b183b11,0x3b403b383b3099403b,0xb518df5ddc01d83b48,0xeda27c76c33e3b583,0xc0c87e8ede0edc0076,0xc1dcc547722d1dc41d,0xafc775131dd0f5500e,0x201d991de01ddc1dd8,0x9aeedebbf877a07791,0x477e077d077c33e3bd,0x3bf8dfe7d29a78f97e,0xa3c0976700942a3c00,0x3c2168f066b1e08cfe,0x590b6ff200909f6ff2,0xc0f0a67c779076607,0xa3c4975f0f100f0e0f,0x180f160ed80f14175e,0x58f1a37e00909fc8f,0x40f220f20063c783c7,0x3ca991e501e4ccf8f2,0x3cc83cc06e3cb83cb0,0xe83ce03b983cd83cd0,0x3d083d003cf83cf03c,0x7e3d283d203d183d10,0x483d406e3d38a8f4c3,0xad07ac07ab07aa323d,0xf0a0efe647af07ae07,0xf644d0f6200700f600,0xc19cf8f6a0f680f660,0x3c303c003b383ad001,0xedcd47b62eae8e3d80,0x1eec1ee81ee41ee01,0x3df83df03de991ef,0x3e183e1001c03e083e,0x7c707c607c5323e20,0xc107cb07ca07c907c8,0xd9dfe4038323e611c7,0xdd3c3d803c383b403a,0x63e79aeb1f381f344f,0x3e983e9168fa20fa04,0xae0fac0faa67f23ea0,0xbd03b483ae0efbfc8f,0xddf80700f600f102a3,0xb47da07d9158fb05d1,0x7c1f781f741f701f6c,0xc7e207e107e0329f1f,0x47e507e41d8fc647ef,0x3f483f403f3991f985,0x8e3f6001c03f583f50,0xdc5e9c3f689f9a1f34,0xfe20fe077cd0fde0f,0x76a075d358fe60fe4,0xf407ce07b107890781,0x7f807f707f607f507,0xfd07fc07fb07fa07f9,0x801080007ff07fe07,0x1f8c1e3448edc64802,0x5080433f73f10066b,0xfc80f1c263b781e48,0x72eb0c807324031737,0xa2a3e101f1e481e447,0x7c01207f40808358fc,0xa10181016101410122,0x8f8607c79333e5c901,0x4d69f00482038ce7d5,0x13972408040799f1fd,0xd63f30bf8f8807c794,0x2610241022479f1fd8,0x1608150814358f2a10,0x471e58543205ccfe48,0x7e7079c3240c969030,0x6ccf807c5cbc40d1ac,0x7d0770076b3d2f8a20,0x70c8f3a0f1667fdc7,0xfb60f8a0f6e5b20742,0xfa8fee455c9c0298a8,0x103e007c5bac81e33,0x48104610441042104,0x909fc904e104c104a1,0x4c90545a4148414000,0xb0b739f20acd79f1dc,0x4905e67d20b820b420,0xf87a1dcc1db020c0,0x78c1dc78318ce0068,0xf18371ee05479f079e,0xc4b73faf51fa01f701,0x7c01f000909f20c820,0x83333e3fc0f57175c,0x380837083608350834,0x766483b083a083908,0xbb87aefe1fa41e8048,0xf8207c20f4cf90786,0xf1f1c1e844ca01d992,0xf9062637c01d83f51d,0xff25c1c01d800909fc,0x690821080107e10400,0x33e4219ac7a2324211,0x8bec27abda88450844,0x470846331c7d307a31,0x4041097a76b6ab7f88,0xc33e42584250424842,0x13cd792138b484d084,0x3324290428842819f2,0x45bdd1c7a415c23885,0x7a518ae5a4f90a8104,0xf242b842b0b442a9ac,0x42c05c77407610b6f,0xf583e403de0dfaa025,0x2044d7a8ff4255bbc3,0xd0208c20c42164b4b,0x1213f9f20fc20f82,0x6fc85d085c085b085a,0xc0efc0eda0ebc1794a,0xb21bfcf90be009410b,0xcb7387e007d407b907,0x1086008060b20141fe,0x815080f080a0809086,0x508640863086208180,0x83508330824081b086,0x608560854084808450,0x86a086908680867086,0xf85b7cdfe403a086b0,0x70849083623cf9558f,0x86d086c085]) (by decide+kernel)
def stopd8_5:=stops 56 [0x1a28bf3428bf4428bf,0xa2fef0a2fc57c2fc3,0x427c5042fc00a27c0,0xfc7f2948fe9011fc5,0x7497e67b1fe0823fc,0xf83a4e17eb81d25f92,0x285fb607497e0e9185,0xe92c5f8207497e0e9,0x8fe0e9084f83a7e13e,0x7e4d3705f887c7f33e,0x93b82fc18a3f8315c1,0xe8fe0dd705f949c7f2,0x2fc15ae0bf24e0bf06,0x2fcf382fce382fd738,0x2fca382fdb382fc638,0xf2ce0bf052b82fc138,0xff8e09f34e09f44e0b,0xfd887f08e09f00e09,0xe0ef1fc25e3fbc1ff1,0xec47f0698f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 840 1981 [0x2cfa534f1f2f6ff3f9,0xe10dc6bac04a151f24,0x1284f802437f690d,0xee20dccfea3fe9909e,0xe125921adb015437e6,0x9b2bfa764871087013,0xbf88720279004d0aa8,0x8730810080b351ff89,0xa08380825087508740,0xe67c86c086a0876084,0x10f0647d633f37710e,0x3e043d843d137710f2,0xf4e9b7887e13e43e84,0xd60ffe4dbc3eb84db,0x89f220021fccf90da1,0xd3370fa72f9b3b2440,0x882006a35a7caaabe7,0x8850884335f910614,0x99f20309b7827a006a,0xda4b5c6eff2443041c,0x7cd13e13d83e084,0x8823c9024110e6bac8,0x60420192228b488908,0xf087a085a088b33e42,0xe435b677dfe488c087,0xe1df8070111a126553,0xc2240223c8ca447013,0x248224420e820a0204,0x4a844a042089f224c2,0x33f3b777e446042d84,0x200704722cae4896,0xc9118110c10ee10b81,0x899003808983bf225c,0x83678ed69888c089a0,0x10ba107610521427d0,0x47d489d032270c9136,0x82284c9140113e113c,0x48007047228ccc7228,0xa723914c114a007011,0x8ab08aa08a908a808,0xf17fdfc8ae08ad08ac,0xc9fc8af08b008a908a,0x45681eb22c422ac22b,0x9e004408b2121e4578,0x3fbea9166078ffdc8,0x85c8a1089d0b6fc8b4,0xfc8a53245b0009045a,0xe6e457045b81f22a46,0x9045c845c045901,0x55801d045d845d045c,0x5f845f01e45e845e04,0x9822882c6460045c04,0x74472308230422e022,0x8c42dea46181918211,0x918e118c648c507ed0,0xe02684650464846409,0x723342330232c1fb8a,0xd809a119e119c0fde5,0xa411a2075c04d08d02,0x6b046a846a0a91a611,0x46c8462846c046b84,0x6f046e846e046d846d,0x8e208e108e03246f84,0x708e608e508e408e30,0xa8fe077f7f6c8e,0x23a4c91d05b0ca02e8,0xbfcdb01748f6d523a8,0x391d677e3f903f891f,0xdc11da076c8ec07f32,0x11e411e211e011de11,0x8a91bc11e811e6118c,0x7c847c047b847b047a,0x647e0e91f611f477e4,0xd64761a91a611a43b8,0x23fc23f81fd023f4,0x2410240c2408240424,0x920e120c5b23502414,0x4288c909090807f523,0x12163a477046a89c32,0xa487048684860a8fec,0x79923584e1ebc921e3,0x82444ef8e4880aba47,0x80fee5b244c2364244,0xc048b848b048a99922,0x43b918a7a48c898e48,0xd1991e011d011b611b,0x48e848e03fc048d848,0x91b826490048f848f0,0x549223bc9213323ccc,0xc7a49296c72490248c,0x49301e47a046e89918,0x125212500ff2124e2a,0x97c231c2e46185815a,0x25a125812565724a80,0x11c42be5711bc125c1,0x4c024bc6fc8f632b0f,0x120007dd1fec1fe82,0x412621238122a1b921,0xd03724cc8e4990a807,0x24dc24d824d424c424,0x8388e315b6996324e0,0x824d02fddef24e4375,0xc093b2b9bc724e800e,0x8023202c6ae493d093,0xe408d01dc8cb3c9e09,0xd00e823dc57f88e508,0xe4a0049f849f03f87d,0xe4a104a08ab7e49886,0x50c24c41ff0ef00e88,0xb251c2518251425102,0x91957b934c7d392905,0xbf372528743e4a4800,0x4a1848e848083fe91d,0x1a8ae130846484a58,0xffc009a11f02bbcac7,0x342424549030902238,0x247c24782458244424,0x1024d4253024a0248c,0x7ff094d2391f26b25,0xe4620ec0ae09450936,0x8e62bf91c131046509,0x11fbfcab9c6f1c05d0,0x4121c2a48200000400,0x29c125212481240122,0x8e7338070128c126e1,0x123929e11f611f464,0x894b0947093a093808,0xab7589ddff6557ef03,0x564a904a884a804018,0x5c255825542550254c,0x95a095903f7256025,0x5f095e095d095c095b,0x96309620961096009,0x259c0c96609650964,0x7c0e25a825a44f525a,0x324b684b61ee192d62,0x7e3dc0080dc96f096e,0xc0000804155eefb82,0x25cc25c825c425c0f7,0xde25dc25d825d425d0,0xd04bc9ef925e0b0fbb,0x525f425f025ecc864b,0x1c9810980097f097e1,0xc21ee193062afc4c11,0x30e130c130a2a4b684,0x84c401d85dde704fe1,0xc684c604c584c504c4,0x4c884c804c784c704,0x60995124ca04c984c9,0x6499909980997099]) (by decide+kernel)
def stopd8_6:=stops 56 [0x142ef4023cbd25a0bd,0xe82fc1682fd0682ef4,0xbfd088bfd058bf052,0x9f01a0bfd178bf35a,0xf740334bfd0109f01a,0x8c2fcf027cbf04f9c2,0x4f942fdb027cbf04f,0xe18b1fc1f23f863c7f,0x9f2fc1027cbf1d98f,0x13e88bf04f962fc14a,0x2fc13f78bf3409f2fc,0xf8427c0027c9f0009f,0xf8c047f04f8334bf04,0x7f0de8fe3b51fc24a3,0x8fe3b71fca563fc10c,0x85eca785e99fc7f0f1,0x85d8c785f9e785fbc3,0x85d94785fb6785fc07,0x85fbcb85da0785d947,0x7ef0b17e0a5785f827,0xf111]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 820 2384 [0x404028000420959083,0x613346b25e4770d5a4,0x99e13a933a1338133,0x26882fc9a109a0099f,0x49a409a3097a095a03,0x4e5a11c1e934c134a2,0x6880a12b617b935013,0x30d2668d735f259c56,0x26ac26a826a42fc9a,0x66c25ec257026b426b,0x4d884d804d78926b82,0xa04257426fcb2e4d90,0xe13f8101826cc0e280,0x26d426d025a0537ae7,0x25c425c07725b426d8,0xa4ca04c484c404be19,0x521348133a13386a5a,0xc26e026dc374935c13,0x7d6193722a92578016,0xbd0b926f026ec26e83,0x4af801d0ac9be125c9,0x69426542628c92e42a,0x69c9c009bf12926bc2,0x80e1a4b00402516cb8,0x4d499e098b324b98a8,0xa04e10925840134270,0x4cf84cb04c604bf04b,0x93886a4d804d504e18,0xa8271cd49c60327144,0x8d097f097515258801,0x390249633bf349a009,0x264026382600c93921,0x26ac27280cbf4f2660,0x4b205dfbb4f4f26c4,0xd09cc09cb122040141,0x939c12ec2a4b48ac9c,0x9abb2644263c2604c,0x4e884e804e784d304d,0x3813cdc9b7124d60,0x9a20992324bb99c965,0x27482704d49b809ad0,0x3324b3002e89e9274c,0xc3a4ea8693a87bac99,0xd04ec84ec04eb8193a,0x4ee84ee04ed86da4e,0x4f084f00993be7a4ef,0x464f284f204f184f10,0x4f411bb864f39e93cc,0xd813d613d43b93d21a,0x4f791a64f71e93da13,0x30327c8f49f109f032,0x64fa84fa05259c4c9f,0x9864f085275c0108d,0x7dcc93ec17e4f484f0,0xec27e827e427e04d52,0x27fc27f827f427f027,0xf81193b013b06b2800,0xd027bc27a827880ca4,0x30a020a011527d827,0xa070a060a050a040a,0x3aca0b0a0a0a090a08,0x35c728342830549f33,0xe141c13ea649eb09e3,0x4cc942414221420141,0xb050a852850276428,0x809da0a180a170b965,0xd8286427b02790f496,0x27e427e0286c286827,0xc3a7194282b9280877,0x9943c16dca1d0a1c0d,0x4c94407b6e1f287c0e,0x61b1f4ca51101cb288,0x4fd11f0e6e59448144,0x60a25232854c94062a,0xd8514051386c9db0a2,0x5246507050204fe04f,0x9fd0d28ac8ca2a0394,0x5a145807283c281454,0x145e13fc145c13b814,0x42c3b2840c9410140c,0x642794623b28c04c39,0x93da13cc12d213ba14,0xa8a93fe14a340a330d,0x360a11325048503851,0x61f28948ca1c0a370a,0x74c941467280027787,0xa391328e08ca262328,0x28ecc947464a0b0aec,0x3e3dab28f428f013fc,0xc93c21480147e6b0ca,0x36e02524729082904,0x82652180210afd8506,0x4052385231a948a148,0x814961494149217e52,0xca4f0a4e321949a149,0x9f00a5203294429404,0xec28401b8012a0a530,0x295c29582954295057,0x96c2968d7929642960,0xf3032974c94b847772,0x1e7dc7297c2978549,0x5319ee53105308530,0x53385331a94ca06532,0x605358535053485340,0x80ee53785370536853,0x194e664a7232538853,0x2a0521853a89ea53a0,0x194f06a53b9ee53b05,0xa4d3594f47b8653c8,0x9028501b90a680a63,0xa7d0a7c0a7b0d569c4,0x20a810a800a7f0a7e0,0xa142a103434ca830a8,0xa202a1cd43f4a86352,0x359514640410a89132,0x42a30d4a8b09670a7b,0x30fd2a384c967032a3,0x4780126675951e17dd,0x15204784727b9affb9,0x12b00af0a995241522,0x502a4c29f029d857ec,0x29802a5c2a582a542a,0x4d054c89953014fa6b,0x530854e854e054d85,0x40aa00a9f0a54f053f,0x4065509a9728f42c09,0x488154815461544003,0x3252a85278eea948a1,0x2c00b00a740a690a65,0x529ac38b028601ba01,0x2ea775d1c280020505,0xf0a77032a9c2a98d4b,0x2a2c2a202a10f4dca7,0x6e6d32a782a602a4c,0x82aa53501a65548554,0xaac3d0f255586d32aa,0xc294054a55686c9680,0x64b41ec34d32a6429a,0x53605331954a460d3,0xe155c6a54f8546053c,0x155]) (by decide+kernel)
def stopd8_7:=stops 56 [0xf0bf7978bf34f0bf,0x334bf78109f00f09f,0xafc7f3408fe2051fde,0x64bf240d92f47723f8,0xc962fc14a0d92fc103,0xf340d92fc1b288bf06,0x649f000d92fc1b378b,0xc8334bf06c8427c003,0x1fc9262fc26a48be06,0x6e48bf4c3f124c5f26,0x63f9248797e0b71fc1,0x3f842c7f085922fc19,0xf82347f2408d2fca3e,0x9a0c7f0ae8fe15d245,0x8e17b28917a485365f,0x45f92185f8204917e4,0x7e4812a5fb6245fc02,0xa0245f8514917e48a1,0x8917e481aa5f92b85f,0x9116e48b17e08916e0,0x68917e4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1039 2631 [0x805400531052b0219b,0x6995626a54d054a055,0x694da2a45599a95640,0x429c057252b819b236,0x50ab50a81032ad029d,0x542ad84caa00a9b0a9,0x6e14a22a5aa7e53b02,0x2c4299cc94b0157015,0x4102c0a1c06ec04b40,0x59576157415721b140,0x1053c855e855e0ed3d,0xfc2af8365448543054,0x608560054b052a342a,0xce471717e557055405,0xa554854b8541992964,0x1f15862656101955e6,0x52b14ca4ac43df7d67,0x90ac80ac70ac63dcdd,0xacd0acc0acb0aca0ac,0xb4054acf325671efac,0xc43df7d656891cd372,0x5034ad30dcad215b4a,0x2b602b5c2b582b542b,0x856e056d856d056c89,0x5670021056f1af256e,0x92b842b801fca56f8,0x730572857205718571,0x40ae90ae80ae70b965,0x15a664ac70ac61dcac,0x374da57085700595b0,0x76857609b72bac2ba8,0x2bc0b7c95de5a57705,0x56c85640adb95e224b,0x8a9657991f2bc84a4a,0x95e85a57111f372564,0x82b502b402b282bd44,0x24af72d2bd82b8c2b6,0xa565857d1695f215f0,0x6e056a992bec495c81,0xb372bf82bf42bf0765,0x2b58c95fe159827b,0x75092c082c042b942c,0xad73256699dd9bda5,0xb032d2bd0b4aeb0ae6,0x60a1608012c6b0dda4,0x584858406960e160c1,0x161a1618161616146a,0xd5f759620161e161c,0x5e569c40c3d2825e6b,0xc48003c00202c4475a,0xb058a81962816266b2,0x162e67deed6144058,0xa2406f4d60078a963,0xf349d2277bbc5f0c78,0x58d058c80040a7,0xf858f058e858e058d8,0x412f03d65908590058,0x8164606e964427d7e9,0x80b270b260b2535964,0x2a0a6965217cadf0b2,0x4b2e0b2d0b2c0b2b0b,0x32cc82cc42cc02cbc7,0x59b059a859a05999ac,0xb390b380b3700ed0be,0xe0b3d0b3c0b3b0b3a0,0xb420b410b400b3f0b3,0x70b460b450b440b430,0xb4b0b4a0b490b480b4,0xb4f0b4e0b4d0b4c0,0xb540b530b520b510b5,0x4c02c8c2c442c100c,0x100b20a6808406efa5,0xfb9dec2880b5523c13,0x80b571dcb560042032,0x702d6c2d684cb590b5,0xb5f0aaeb2d782d742d,0xb105b09e97ea96c064,0x5f96ca16c816c6265,0xb065b485b405b385b3,0x8d619432c903404235,0x881a7a504c82dac2da,0xda1b96d806eb47cad3,0x2dc029a5b78a96dc16,0xb740b730b721d2dc4,0xea16dc07194b250b05,0x780b7735808a16ec16,0xf2dec54b7a0b791dcb,0x8a081c05145a5be01,0x228553b9a2ec96fa0,0x6e5bf00229687f21c6,0xcb820b810b800b7f32,0xde39708008a17062ba,0xcb870b8635e4b850,0x72e2c2e28f72e242e2,0x32eb43cad3881e7b6c,0x587d577287af29cb8c,0x705c681c7cb260b061,0x5c885c805c7802185c,0x2a172817267bdc5c90,0x2191f2d802e582bb97,0xcc2e603754b9703d60,0x860820051602662b02,0x90b94038fa9bcd0700,0xb9d0b9c0b9b0b9a0b9,0x20ba10ba00b9f0b9e0,0x9c0cba50ba40ba30ba,0x2e9c2e982e342dd42c,0x585d51bfeb2ea42ea0,0x5e175c175a17586a5d,0xbb235e4bb10bb03597,0xaea5da81976864bb30,0x4058905839bfba5db0,0x6e065c705bb009a059,0xab852ca4d7bf977017,0xdb85dc85ca05b79345,0xeecd602105dd002285,0x72ef801142ef42ef02,0x4065e081f2f002efc7,0x978a07a97881786178,0x2089e9405a3580843b,0x5cc8196b03acff2b4e,0xf202f1c2f1829a5d60,0xbcc0bcb1d2f282f242,0x40f5967e14bce0bcd0,0xe81aeb0cbcf3d772d6,0x26a16801632007c3a5,0x73416fc7b96b4037c0,0x410a5e905e885dd069,0x416b6065ea05e99acb,0x4800410bd5152808,0xd619ae97ac64334b42,0xda0bd90bd81dcbd71d,0x7ba17b817b63beb0cb,0x2f7c0cbe968617bc1,0x81634007657e6eb2d8,0x965cefb96b8026c168,0x742d18f432f802d142,0xc78be1032e6c2e002d,0xee5f205f18697c46b2,0xee197ce14a5f305f28,0xf05a3800785f485f40,0xe87ad501088e00d05a,0xfe5f505ce05c085a41,0x4163637e5840581326,0x718026e01681692165,0xc87dedf3b882417d60,0x61ac32dc0d628b610b,0xc2e082ddc2dc02f25f,0x50bad152e782e742e3,0x1acbed352b802c38bb,0x34178c17783b865f7,0x5f781f54bd11dcbe8,0x84804d05f905f885f8,0x5a85a50595858e05,0xb8bf40bf3028c0a09c,0xb621dd4ce67ba42ef6,0xde02f25fb1acbf51e8,0x10afe2ee02e982e402,0xbc70bbd0bf80bf70ae,0xdcbea0be20bfa0bf90,0xff82ff42ff0dfcbfb1,0x93008300430002ffc2,0x80a3b98081806143d7,0x1d0acc071530180f9,0x54bae0b9f32ee5a58,0xbbf980a6b302477302,0xb2c0b1d0b0a1581366,0xf2a69413900b60b4c0,0x82bb8ba732d45b18a5,0x2854b1f2f202ef82b8,0x2c2c02703030302c30,0xdc2d342cb42c780134,0x14ae104c303404e802,0xc605c185b89ad68b64,0xc3d525d785d405d005,0xd06071e9792177e07,0x786081a9ae97e60780,0x18226fe60405f]) (by decide+kernel)
def stopd8_8:=stops 56 [0x2578b725f0bf3448b7,0xfa48bf00489f0048bf,0xcd2fc90427c9042fc1,0x7ed87ae5f938c7f240,0xf0451fc8923f8f5ca1,0xb8427c00f5c9f8238f,0x885c7f243f8bb47f1e,0xf8248fe1bf1fc5623f,0x54bf6c0ad2fe002b4b,0xad2fca02b4bf05682,0x7040ad2dc15b70bf40,0xb4bf000ad27cd02b4b,0x68427c15a10bf07e82,0xd51fcd0e3f89147f05,0xc2fc11e70bd1888fe1,0x47942fdb023cbf0478,0xbf047962fc1023cbf0,0x23c9f0008f2fcd023c,0x478334bf0478427c00,0xe17a10d1fd70434bf0,0x47f0c0ae2fce0feb8,6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 762 2828 [0x13b00b80b2e0b1309d,0x2d94827b01e19ccdfc,0xc5d485c885bc9acc4e,0xbe30bca0bc014b2db,0x840b4e1ddfcc130c12,0xdfcc141dcbf00ba10b,0x13c00b90b2f0b1409d,0x7a0c4e2d98c0786740,0x9617822965b78b920b,0x58f9df9013a182a17,0x8d609e805d05a78598,0x9c5b390572b305c305,0x2325b9019832183018,0xfa4bb60bb00baa0ba,0x68f5d9798178407aeb,0x6fe52f94306c006830,0x278307430700f97fe,0x85a8059885901df93b,0x54414028d0a09f005d,0x2da04f3080307c3078,0x846184418422aecc4e,0x20a996ee2e8cc96e61,0x5e905e685e18612861,0x7e26fe614061386130,0x2183a1838181418001,0x6061586150196a2185,0x7d61985a3a6148ee61,0xb52000f1530bc30b87,0x110c0b0c0123974864,0xe860e060a99cc130c,0x98619061886180eea6,0x7030d830d430d0ce61,0xe02027c30dc307430,0x17816a6166416422b0,0x2716d2173882a027e0,0x3aa65bb8ba5325ba06,0x30082fc874bce0bc43,0xe18723b94330e03030,0xc98743b96a800ba186,0xab930f48cd30f030ec,0x1f861d9ee61f061d09,0x84188246efacc40326,0x98881886187e187418,0x77ae3988c3b988a675,0x3e4c430c402330f04f,0xb0a38f662381e4c443,0x9ac00f153120c8cec6,0xa98927b560040ee147,0x9603d6625800786250,0xa15df5aa5b7194bf80,0xe00614861b9bf980,0xdc770a38f4c4c12148,0x2fd53138c989a06519,0x314831443140313c77,0x418a6646781dc2912d,0xe30fe43772c15ca802,0x8ac18aa7b9b98a865d,0x64378e62c0eea98ae1,0x862d033b0ee1490531,0x2c3772c13cae05c33c,0x317431703138316c37,0xc610c600c5f153178,0x410c640bacc630c62,0xa98b86534866329ac,0xd218d02a63386ba633,0x8d87b5f31ac31a8498,0xd3174298a867d989c1,0xdc1a63691cc5e0c571,0x1c831c4498e018de18,0x98627860286248ee53,0xc750c7402930aaf263,0xc760b82395c07867a0,0xa0c790c780c6e0c770,0xc3140dfcc7c0c7b0c7,0x7d0c6f1d81fb00e19e,0x28861b86250ecc7e0c,0x24c610c600c58329e6,0xc7f3398f41558528,0xcc6232641064099cc8,0x819066731f831ec8f9,0x8cc98a418521896190,0x90c190a6b31f02ab31,0x84cc890c88321990e1,0x8d0c8c326eb322c322,0x5991e47323854b8a0c,0x102732448cc900c903,0x2619241b196da2a199,0x4b864b064a864a1199,0x64d864d064c864c06,0xaf264f064e85d9864e,0x1944194219401a64f9,0x6651864c864801990a,0x6994e194c194a19484,0x643065491995007ee,0xad1332b0cc66558655,0xc880caf0d32b834c,0xb32c45b7bdcc870cb,0x65b805c5065905cc89,0x4c32483234c980a3b8,0x2d032cc5b395326832,0x8ccaa1dcd0068328c3,0x25b691996c196a07d5,0xb9157732e034cb72df,0xbe326c3250c94c8a0c,0x7032543238dfcbb316,0xbc2332ec329032e832,0xe1d993a192c64cbd0c,0x58eccc00ca50cbf0cb,0xc9732660861b89e64,0xbf3298330c5ab8cc2,0x96246662866206ccab,0x33993064c291d996a1,0x871bb33188ccb60ca7,0x23331c0e374d0e3f75,0x2b1eb3320544180295,0x85530503029635801e,0x32c332833240020817,0xc33383334333000003,0x999334833443340333,0x98795a71064f6dd666,0xb4d335833540ccd41d,0xe28551de0f5ba66b99,0xc3f3fe6d375c733602,0xc14100bd07f0ccd42d,0x9b4076fec2950cd923,0xc19ba19b819b619a81,0x9e75c66700a99be19b,0x71867109c667085fab,0x672867206]) (by decide+kernel)
def stopd8_9:=stops 56 [0xcbf826ae2fd7412cbf,0x8f65717e0eb1fd703a,0xe82797e29f1fc7b23f,0x717e0815c5fca5c5ea,0x5fae185fae0a997e79,0xeb812a5fb65c5fc05c,0x5c5f8515717eb8a17,0x717eb81aa5faeb85fa,0x5fae2c5f8295717e09,0xe18d5c5f9a5c5fae44,0xe01717ebaf17ebbe17,0xe085f83f5717e01713,0x897ab819a5fae084fa,0x5fca185fca3c5fca04,0x8f60f51fc2423dca28,0x87f9488bf9408bf07a,0xf28d17e52d1dff0eff,0xf28013f28017f2af17,0xf847c7f1a68bf28213,0x609c2fc23e2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 802 2544 [0xd7f2db40cdb70cd2b7,0x6e20c118666a86db87,0x954ce00ce713866731,0x83840284017c1ba7d7,0x19d006727281c20d06,0xd819d619d419d219aa,0x19e019de19dc19da19,0x5b99e819e619e419e2,0x3584e67a8bf86e99ac,0xcf90cf80cf72333d83,0xfa99f80667d867d1ac,0x33682eb0ddb733f44,0xf0cfe0ce8232dbc295,0x61a0464d010d000cf,0x430cc93d343341029a,0x7401a0d060334d0501,0x848684068386801ac3,0x605343342c8cd0a326,0x687819a1c7a686868,0x510332874d1032670,0xcd120d110d010d070c,0x667489336c0ca6899a,0x1d34d150d070d14138,0x68c89cd180d170d16,0x8d268e868e068d868d,0x332cafcdd6197d3478,0x19a3e15df733700514,0x800cd3374f5d4e6750,0x9219348c3488348434,0x349c34984e19a4a466,0xfee99d62a66f0534a0,0x8c017e19981605106a,0xa0808361a52071a02,0x94aa19c217cbbfdba7,0x232dc02ddf5865b81a,0x533f033d854ced0cec,0xd0068c866959acd2a3,0x4b00fafe9cd110d083,0xd2f17f8cd2e0d34b43,0xcc34c829a621a6007c,0x54d3617f34d434d034,0x9a681a1eb34dc4e9e3,0x20e00a3866696d7f0f,0x869c1933dc8f99dc2a,0xa4006006670051869c,0x4fe66b871f1a742fe0,0x881ea69d9194ac19c4,0xa043ba87c399de2a5b,0x69a7a00341a7819ae1,0x10d400334d3f0d3e32,0xd4332bf871e4d420d4,0x5144e6a209ccf01574,0x242fe6a39934335183,0x480d03038292199e00,0xc14a00c10cd000a40d,0xbddb9f1a941a926b5f,0x52b867186f938b95b,0x2461f5ff599e22a5b9,0xf758f21f0f599fa19f,0xd210bf35300068352c,0x4e0d440d410d4d1394,0x6106688ec0a50d4f0d,0x505041d02970a0a580,0x72e3548354435405fc,0x614b019c8469f9777b,0x7667e86a986790a96e,0xd120d0a0b935543550,0x4545fcd580d570d560,0x34b03568356434783,0xc23356c353c353834e,0x9c3d66ad89cd5d0d5,0xd3f2399e62aeafe6af,0xaf91e4d4f0d4e0d480,0x30d620d610d6023ea6,0xa60d640d4f0d4e0d6,0x6041e014c00c30cd20,0xcb740a590ce532ac50,0xe534e434b477267a19,0xc07e354d6417f35944,0x5019ad21ad01ace1ac,0xb0340035ac01148e6b,0xc035bc35b835b4f735,0x6b98a9ae47a6b89935,0x326ba8022852186ba0,0x5dd06bc0935dcf4d76,0x6bd06bc9ee02286808,0xfc7aee6be86be06bd8,0x5d4295029b001afe1a,0x735b029d8360401143,0x33610360c36082a3cf,0xacd880d870d860d851,0x8b0d8a326c485dd9ef,0xd8f0d8e0d8d0d8c0d,0x51e1af21ada67dcd77,0x6c986c906c8899b201,0xcb06ca86ca1af25478,0x66cd06cc86cc06cb86,0xa177816de1b3614ee1,0xb835d4367035a0c977,0x201b1217360835e835,0x9b3c1b3a008a1b281b,0x1b3e3b97ec17d807c3,0xe6d186d106d08a9b40,0xb4c64da50da4004523,0x35a4c977c14f047c39,0x9cc9b2a266c50935ec,0x86d51acda90da81536,0xb7802286bb86d606d5,0xbec0d83326be86be06,0x5f606d701f54dad1dc,0x886d806d786d385fb0,0xd4d66da06d986d906d,0xd385fb06c21936d836,0x86dd06dc86dc06db86,0x1b782a6c299d6ee6dd,0xbc00bbf0dbe039b7a,0x64d960d8b0dbf0d02,0x13f9b601b5e1b821b8,0x6e286e219370c0e6e1,0xb86c6068185e080228,0xe381cdc6154e6d886c,0x486b50ef26e405e106,0x6e5002286cc06c686e,0x81f54db90db2326cf8,0xc29e43734766e606e5,0x366bf06b91937382f0,0x36384f36183740373c,0x803748374436643644,0x7cdbc1536e836cc36,0xc2f103754c9ba81ba6,0xa6736ec36d03668363,0xa10d87326bf91f59b7,0xb501b4464dd600380d,0x1bae1b981b8c1b841,0x7335c73730c80701bb,0x4da90da30d880d800d,0x81bb61bb41bb219a66,0x9e80b41bbc1bba1bb,0x16e680b407e7f4e21]) (by decide+kernel)
def stopd8_10:=stops 56 [0xc29a70bf5c3f83047f,0x3385fa46ce17e14d1f,0x2fc10e3f821ce17e29,0x931fc126709f0499c,0xe7385fc1447f0498be,0xc2f41ce2f839ce13e0,0xce0244bd0679c2f731,0x670bf3c70bf0409c2f,0xc2fe01c2fc61c2fc2a,0xbf4070bf0a29c2fca1,0xc11c2fc1aa70bf3970,0xc69c2fcd1c2fd11c2f,0x70bfbc70bf39f0bf0,0x8109f3810bf00709f0,0x44d1fc2a23f912c7f3,0xdb317f98617e7b317e,0x97317e0b317f98a17e,0xcc5fe6445fe62c5f82,0xcc4f80cc5fe6bc5f9a,0x19819a5fe6084f80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 850 3551 [0x154423082980405a03,0x7fb6aec8a1005326b2,0x4440000840080911e8,0x5df1b4172bfff07ac8,0x3432cd925388be5ff2,0x714c9bac3b408709d2,0xcfe7b0a60f4ad0a680,0x844bf56df7254b2218,0x79b4d0f591b927ccf4,0x1200428a8ce5c6a26b,0xbc87e7f2ceb0cd24e2,0x28210803f822a9a958,0x7182c3f3f96758621,0x9042704260842308d,0x6e1922011626468005,0x6ea93bab7c392124c4,0x3928c619d111cabbc4,0xb2960deb67249cb586,0xa710a0022c8e745d8d,0x11c89a5595e789d515,0x888791a04142810a42,0xdb2a8764803823bd10,0xc3f4fe03e84992b3b2,0x74c1cd67799fc843d6,0xa03e8a9f1564ecaaf6,0x93ac3b3fab4e2151ed,0x38e3b9fc4d2acb13c1,0x21c7c8d04085605360,0x21114cfb5e40380724,0xb28e4191334672ceeb,0x3861908cfe51880346,0x5a710b00000c0c43ae,0x43d66d8dc91467f235,0x5980c9fdeb3636f4df,0xb6b0c808614b3a00d0,0xa1eb4f71b25696484a,0x967737635d62cfa369,0x41859d619246758b4,0x32726b7144f31a0e40,0x96d127f77832d69da6,0xac32a9675bb1bef26c,0xb9ed922bbef700f81b,0xc598e6ff7deba9ca1e,0x4e1ebc95b9210f5fbf,0x5f97a3d6654a612d21,0xfef4c5e4d0f59b3fba,0x259b2e54bee22fb192,0x85a1071c00c232680d,0x6bf3713b40d060a160,0xb89d507543dac83e19,0x2c69bd006842cad8bc,0xbf5ad993c9c3f3fa72,0xf87f2196b56134b6c9,0x42b6cd41c217003b93,0x5311c197f647beb015,0x35a935a656deec8cfe,0x5fd7c4ed8488840409,0x539c7ea87aa2e743d7,0x268e4d20068266c1f6,0x74b33feb0ddc8eb0cb,0x89e0048c92724f8995,0x880b2196b9febb0734,0xf65fc8bec93e6ab380,0x84075cfe02e161b337,0x55ddfcf13b81224646,0xcdb574d187f21eaeaf,0x449ed3ec5f9003417a,0x1391ae2439de4b3359,0x1680b8155c5ad954f2,0x1590cfe2860217814e,0xeb5e2a0827742e4685,0xd3f90ad66acec5dce8,0x7f24fac32fb9dba15a,0x8db42692d1f3d99576,0x507116112df8b39449,0x6000e47a6ce4a7269c,0xc1e2950613bc0a1a08,0xb24f520f23719d7a3a,0xfab93764043033a22e,0x11112fc804330b6b20,0xb17a40218d4708ea62,0x24021865bd24964877,0x40430597e21eac598b,0x1ea48c02193441fb94,0xf31f60f46e772e918b,0xba8801a322a96660b8,0x221f0e021895359449,0xe0f907010c2b1bd6e4,0xc1010cb720e591591,0x29c7c39631fd57b501,0x6010cca464eb180431,0x224397f5acb9883897,0xc93e4ec18b24021859,0x22ed4b2fee8f075ec1,0xcefa8ab1008617e46f,0xa62ff22b6f13264f7a,0xb1d613ec546c26d232,0xcaf9ce1b3bb22c518d,0xd33b2010c5ef8831a6,0]) (by decide+kernel)
def stopd8_11:=stops 56 [0xe68b1fc1223f907c7f,0xfd23a3fc1547f8298f,0x942fdb0674bf0ce8c2,0xce962fc10674bf0ce,0xbf0679e2fc33a109f,0x9e50bf067b62fc19e3,0xa5f833c117e3131fc1,0xd117e0cf2c5f833c14,0xf1df8efa877d43f833,0x8c7f0678427c19e009,0x978fe33b1fc85a3f84,0xbd8244bf82b8244bf2,0x3f87a41225f85ec7f0,0xd71fc1ae0912fc3d2,0x97e301225f9e04897e,0x4897e501225fb6048,0x581225f82941225f82,0x93e001224fa204897e,0xf61d71ec3ae3f84048,0x1fe0b23f93dc7f2188,0xd84925f8924617e689,0x924a17e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 597 3801 [0x3b39474756440a0592,0xe598e52c90c7d48378,0x3a9b1f5200e0200e08,0x1e4d166f7f537dde89,0xd4d102a0d0c0862107,0x2296a75e97aa5644ba,0xe51e643190ba5a8d47,0xc9321b721775445d18,0x1485321f71177246f1,0xc258a64b467765e8bb,0xdd58d28b9a646d99a5,0x4edcedddb6485dc444,0xa598e59676e46f1c95,0x8f979947f577120d6a,0x3b5e48634d2a98e2e2,0x2965ccbd9cb3362139,0x262cc5d88724598903,0x584eded63bfd56d751,0xd66cdaddc77f1150cc,0x7af68dfb1efc51dd8a,0x72a4aca8d132aad9da,0x342c7b74bfd1f2f274,0xf7ed7911ace757459a,0x99339618e034a63df8,0xa3bd7cbf9c64ec2b18,0x9a78952ceb6a7a7b38,0x8684ff98ed45b5c7,0x72480f0ab2143cc8d1,0xa861f520c3f2bc4994,0x93886807053403104f,0x9e4e0c817068904350,0x13754b22693507241b,0x86c474e5a9072c7071,0xae387544443c90a200,0x29c018a472d437790f,0x6fbf10d100a22086e0,0xc60e42ed1ae7e3a390,0xee3931c422a9662291,0xa2e87945588fb0931c,0x5ea2ec898d7754c5ee,0x6ae62f6397d6b93487,0x64c5815a06418a6db2,0x4e56c221c8a7416b17,0xc718f3652b4fbca5bc,0x1c800a780630592626,0xa40c03450289021c04,0xdcb5536e8538320f96,0x5c91bc723475bafaf4,0x72978dc95c66197b2a,0x51f32d935fb5b24eac,0xe10e4054054a7e0c3e,0xf193e033b02b82d61a,0x88e8e4c983f9dc53a8,0xa21d00a8806385a766,0xa4d954fba1bed6ae3a,0x4c6db2c9b3eb375628,0x721c888d6af49ef473,0xb59471f7d651c8475c,0x1c11c72ec7d62ee4b2,0xde8e4aad11674a3d60,0x3c64eaa00d1ac03823,0x13bee619d2ac498fba,0xa5f8fe348e5d4fdcc3,0x3bfee6d88c313]) (by decide+kernel)
def stopd8_12:=stops 56 [0x9f124962fc10924bf,0x7f1ee8fe1ab1fc4921,0x823f86647f3468fe30,0xfc10258bf040812fc7,0x8127c00204bf340812,0x20cd2fc102109f000,0x3eb01f580fe1031fc1,0x2fdb1e2fcf402ec78a,0x2ed01e2fcf142ecf14,0x2dcf022dcf5c2ed01e,0x5b1fc3a23ffa1fcf1a,0x85f83f4f17e00f13f0,0xf1fc8663f9e084f9e0,0xe3f88fc7f33c8fe68,0x54cbb1a08be30717c6,0xc0054c9f401532eca0,0xc2fc602acbf0a98427,0xe3024a5f84147f0828,0x617e3089e5f93e4617,0x6642fc3523f86a4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 877 3979 [0x287d207c985cf9008b,0x327cb8ee7cb07d307d,0x8cfa7233e7c74dcf9d,0xc884a9f523b6f93ea0,0x8339f2a1f241f285a7,0xa007c467d3916f64f9,0x133ea820680ce0c8d1,0xb84f53eb40cfac0fab,0x3293ebc770fd00f83e,0xdc01a0d00f83754fb0,0xfb30dcfb200440fb11,0x60fb53dc334fb433ec,0x899f7047373edc54fb,0x9f5e27ee19f725a346,0x4f70020b4dd53ee8af,0xfb9a000168d1c7b0a7,0xbe0fbd2d3ef03eecaf,0xc20fc10fc00fbf0dcf,0xfc60fc50fc40fc30f,0x440a783ea82cbe4fc7,0x6c1a3c7710ec3f200e,0xdb07e4800d053eb420,0x5327d88ee7d787e507,0x2c54fc20fbc0fbb0fb,0x4fce0fcd0ded3f303f,0x5dcfd0327dd053f3cb,0xd20053e1f562b3f445,0xfc5153f0c3ef4cbb8,0xd20fc40fbe0fb70044,0xf583f543f503f4cb4f,0x9e7eb89e7e307df993,0x3f6010f00a803eb076,0xd70eed1a443f683f64,0xfdd0fb20fdc0fdb0a7,0xe6e7e687ef07e01954,0x5a7e719cfc1327d989,0xa647867f016a79fbe,0x3f88c8d261fc2007c0,0x1f9dc2220053153f8c,0xfe60fe523cfe4141ea,0x3fa83fa454fe80fe70,0xa9803687f607f59ac3,0xbe2a7f699278456ee0,0x5171cfd10f3b808413,0xc43fc02fcfef0a7f70,0xf50ff4153fcc3fc83f,0xfe03fdc3fd801b40cf,0x781a54770a8401083,0x3fe4770cb560914152,0xf83ff43ff03fec3fe8,0x4008400440003ffc3f,0x1c401840144010400c,0x201420123beb402040,0x1fc800827ba0182016,0x2f1ff81fdc103e0d2c,0x3c40384034afa81d4,0x4f63d0110dd0101394,0x6202457fdcd40243ff,0xd0163280a880a19a02,0x190d8f4060550170d,0xdd00a0ffe101a0faf1,0xf1940744070cd01b3,0x844080affb1e80f88,0x3d024102333f740884,0x6972be7f29ec1542,0xa20ef4fff0fef03c82,0x4e67e502610251d39b,0x8149efea000205020,0x98e816881608158815,0x87f80410834c07f30,0x622060205e205c7a80,0xba04820662503223a0,0xd321fce206a20687bf,0x81b0ea0041fe210440,0xa80330064081c081b8,0x7740e840e40a882e0a,0x90208c1a6c1a683fa0,0x3b0a8409e409151520,0xff2103e103d103c10,0x8e5e4ffa1eea139003,0x20822080207e1f6287,0x362024201c1f622084,0x206c205c2052204a20,0xc4118ca08a20882086,0x941a7041244120411,0x43ddd40103fcc24582,0xbc40a84098cd00f004,0x1a40324412c412840,0x2620983b8546170558,0xd3c0d3a209c209a0d,0x84f2848b8a904e104c,0x1440fa0a0068278542,0x9393ee873a83e41484,0x1610530b9e627f953,0xc101510140faf10541,0x561055102c101d101,0xb105a1059105810571,0xe811080d01a0b86505,0xf8ee15216ab8e82e8e,0x78cc6ee5246057234,0x5e1540dc40c440b44,0x2a5120ab96c0ca1dd,0x4f3041403500ecfe9,0x5c805880287fa0543,0x7d909e71f27bd0d75,0x230813880f880b8808,0x319d05e3282c082b88,0x20c0208e20be7be680,0x420487be74184ca0b2,0xc081919a00e20c620c,0xf94168ce8258824081,0xe20cc6741944190378,0xfea10520d421fd420c,0x80887d98ea01820101,0xa41df282d882488140,0x1bba0d220d01056646,0x6c06a532ee83588350,0xba0dc1bc741b4f70d0,0x3530838168d4820de3,0x7115f70ca41603538,0xa883a0839883906f1d,0xdf501c41683540ee83,0x3548ee839883b1ee9,0x41dc8fee9d74ffc417,0xf35f41a841a041e0f7,0x5f8d547b002029b9be,0x6d107a0dd07933ebf,0x4f41ac41a47683d91d,0xaac000041d0cc741f0,0xa0e620fa20f22796d1,0x1a31ec7a0f420ea673,0xf08408840083f883f0,0x261e84188410108001,0x807c042047a10a2108,0x3c3d08602aa0159154,0x1f000401a403e02102,0x15faa843991ab84aa0,0x401aa810480ad001f,0x478000271d3f777bc0,0x182116211421122110,0x1ea11c007c47a11a21,0x4668488848084785ad,0xc707a1286a1a126212,0x868499ea12c212a1b0,0x9e913c1b83f5097131,0x426c8d09a109910980,0xf084d01a7d42744270,0x1ba8508850084f884,0xdd221e815580e50851,0x4dc9c4f38aa14667dd,0x85388530852885205,0xac8fcfa85508548854,0xad2bfe87a50ac1342,0x210b110b010af10ae1,0x10b]) (by decide+kernel)
def stopd8_13:=stops 56 [0xc2fe3f85fc617f907f,0x8185f8b1c7f182c72f,0x38c2fc613fcbfb03fd,0x8fe305965f881c7f10,0xfdb0c2fcd2230bf165,0x6a8c2fd00c2fca0c2,0x1858bf0430b70430bf,0x3430b73430bf1888b7,0x30bf1978b719f0bf,0x42fc1fa30bf00309f,0x7f180cd2fc60427c6,0xd05c8fe13d1f680fd4,0xa3f941fc1c63f82e47,0x2fc1402fdb402ec35,0xbf8088bf8058bf052c,0x9f0100bf8178bf3500,0xe00334bf80109f0100,0x2ea5f85647f6c1592f,0x2fdb24a4bf0ba8fed8,0x1b14]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1103 530 [0x405842d00d0b323cbd,0x10b010af0fba10b513,0x1d8b7e8ff4df354fb0,0xd0f20c41abcf61561,0x83f282f5f74eab0d75,0x2e842e442e042dc42d,0x5c215a469420842ec4,0x6bf42f00ab43ec0ca1,0xd77f742f842f40068f,0xa98b50c110c010bf3,0x719491a328610910f8,0x12ee6e861994ea1fc8,0xf5e7a86286f1fdd0c4,0x10c81286389a18c479,0x1e865886519363d0c9,0x680d0ce3286688660,0xed5c7433c3ed840884,0x50420c4340cdae9a1f,0xf32020884d884a0901,0x2ae10cb10ca10b010a,0x434cf50d2001a10d10,0x147e43584354435077,0xabc0a9c8cc92db8054,0x10fc4360435c1ab80,0xa1c27a0246c20c81ac,0xe086d9ad0da10d9032,0x688065485e8086e886,0x807788756072a86bb0,0x86f886f00208ee7b,0x7885808579ee870887,0x21c821c621c41baa7d,0xd221d021ce21cc21ca,0x2876087588751ec7a1,0x87689cf343b8550ed1,0x908788efee87808778,0xb1ee87a887a0879887,0x87c89a1f027287b887,0x10fc10fb327e2887d0,0x21f22a9743d0fe10fd,0xf10de326c7a1fe0088,0x711003dc3ddcfaf10d,0xf5103110211011dd0c,0x218666bf1f9773ebc,0x1e8560ee687a1c221c,0x20c474a688288821ee,0x1108129bba1f0220e2,0x291042202c2190044,0x1093dcfaf0fca3d429,0x621c4218824fca0be5,0xac08ac87e08798aa1c,0xddc440110a2bf0e480,0xd1001a3d20cc1ac47f,0xd10c10ab110b0caa0b,0xc221a1baa8868ee5fd,0x10822222220221e221,0x4a884488430ff84342,0x8850884e084b852288,0x899ee88908588ee852,0xf085e885885f286608,0x877086a886a0866085,0xffa8dc87f887d08778,0x11402b102a822316bc,0x5083406b306b211151,0xa8809ec091c08b2083,0x111191118111711160,0xee40ead0e560d7a0d1,0xb111a0f9f0f710ef40,0x104110010b1111c111,0x44111d1dd10811061,0x211211120111f111e0,0x126112511241123112,0x7d7885b1ee89399f5,0x22520034225057e1e3,0x9f623ba21a2254218c,0x970896889606e8958a,0x42d8b6342285610d88,0xfd10f410e510e4329,0x86841b035a015910d9,0xee898889808978ee8,0xd84382602207d88899,0xca55429834a46108b3,0xdc1ad40acc84c5a77b,0x3bd43ab835ec247420,0x7444d844d444d044cc,0x8868085b9ee5238908,0x8f0220889b815a087a,0x7222702bee8750efa4,0x7a2743ba25e221c22,0xcc0443dd28538e9490,0xd6c056a416000043c0,0x89d88838e923e10700,0x477443c4e6022089e0,0x8540e94927b011044f,0x10720d6e056c4064aa,0xc29284843c227c0088,0xf087b1942e0450044f,0x8a108a0801f015b887,0x22887a8a18490002a8,0x887ba28a1ee41df0,0x2290228e228c1ba242,0x84230480aa043e210a,0xaa152213a3b292c425,0x85c885908a508a489e,0xe015451790e610cd32,0x8221015c01548fd8b3,0x1d035c08a688a608a5,0x65585e9054484f684,0x8908a888a808a788a7,0x42a9e757872b86bf06,0x88220a220222a622a,0xe22662260224422200,0x10e73399f662290228,0x561134112311551154,0x24fb311461dd15711,0x8ad88ad0ee8ac9ea2b,0x4226a22484743a0ce6,0x81147113e33a278227,0x6745784574cd15c114,0x90228e22c222c022be,0x98211a0784401f6422,0x942fc42e8ce8550e94,0x10c0ae47cc874886b1,0x44494444420ec1ae41,0x208b188b10944d844c,0x84421f6422ca3bfa8b,0x8ae0893015d085d9a,0xeb828a0223801d8223,0x88b408b388b3013182,0xb688b608b588b508b4,0x3285e985451ee13188,0x8b788b7072c068986,0xba08b988b908b888b8,0xf7d68bb88bb08ba88,0x5f045ec45e845e445e,0x4460045fc45f845f44,0xe1a30627d518203460,0x35d028a8224015d9e,0xc388c308c288c2041e,0x8c588c508c488c408,0xf1222308c708c688c6,0x4644f701040d190118,0x1baa7d819449c3ebc,0xa0d76089205787b801,0xcb21a2817aa0000107,0x24e232623247b80821,0x232e232c232a23282,0xb5f3ebcc87e8076233,0x59cf700ecef9b9f745,0x68efa33266be5f94d2,0x467446704034466c46,0x8d088d008cf88cf09,0x68c5628b02251ee8d1,0x2088ce08d288d2194,0x45986fcb2e8d388d30,0x2c46a00e4c0af445b8,0x45e020f81af0145c11,0xe50ee52a2c46104608,0x88cc88c988c907d787,0xc0082235423522a8ce,0xd688d608d586e9ca01,0xf845bc459c6df95da8,0xf128c288bc8546b80a,0x90546c4c9ba360651a,0xe8568da092e8d988d,0x81af40afc45c045a00,0x1119e112715461845e,0x8db8546d84a36a2404,0xd200945b2e8dc07d80,0xec8f8898058022e222,0x1941529518230e2745,0x2e438bc8dc9901044d,0x465446e84a31022f82,0x8d3080788dd88cf9df,0x8e46f8ca37a251bc32,0x65855189117d11731a,0x5d0efcdd1a70041134,0x8e008c508bf08df894,0xe51c113d1a13be8d10,0x445d445a8efdda79b,0xe208e188e10911340b,0x588c188bf8ef235f08,0x1511c611c50a54688c,0x668471c465c54e5a0d,0xac11ab139472040404,0x1176003813cdd1b511,0x88cd88cc19d18c1180,0x4724b51b911ad32808,0x31a230222ee36bc9e9,0x472cf68e5190ff76a,0x8f601d91ee57079473,0x543ebf72b91cd15113,0x423467b56000190910,0x3a223a0239e239c239,0x4cba6a3a823a623a42,0x791d803475c4758475,0x28ec8a93e02711402c,0x4754469034cad09ee3,0x7847744770476c4768,0x8f086e434780477c47,0x478c4788cfb879b1e]) (by decide+kernel)
def stopd8_14:=stops 56 [0x40d8bb40d8bf6c50bb,0x22fdb0354bf6d70bb,0x47f6c0a92fdb222fdb,0x7ed8d17ed86ae5f82a,0xb6bc5fb6f85f8635b1,0xb6085fb6004fb6005f,0x7893ed81e25fb6084f,0xe97f05d1fc1e22fb60,0xf04e8fed813a4fb604,0xee5331fc4963f82745,0x1fc15e3b82bc7f1598,0x1c8be11517c22a3fb6,0xbf400952eca0254bb1,0x254bf440952fc10254,0xc00254bfbc0952fcd0,0x32fc12a109f0009527,0xe13f1fc27e50bf280a,0x797e451285f940de97,0xf09d8fe13b285f9449,0x43b2fd26650bf2990b,0x1a250bf28]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 794 4580 [0x43f26dbdab1cfdcd8f,0xc90fba69957ddc9063,0x1a12486dabc6bf3dc7,0x28444dc87ea914c07d,0x14421f7f720d1c46bf,0x250a583ed1b0014641,0x211f92a425308758a1,0x4520839407e9c5147,0xd47b52d8b646c1051a,0x6d0d92e80f3dfdea56,0xc8558eb8dc7e29c517,0xd8abf59f63f2c91a5e,0xecd11c9b8fd520d937,0x28d82298422700b11,0xb81f0c92208b332361,0x9bfb15ed7fb263385e,0xfca4f3fbc7d78fd717,0xb111cc93c46ea93bc8,0xa71abf9f63f98bb26f,0xba924604964a621f8a,0xdf6cdd9bdc8a621f33,0xfcae510e58b0fd36cd,0x23f257229e6426e9a9,0xb91bec9324ce995ccb,0xfc4dc83ef643f2cf,0x492415dc6c8d860809,0xefe7dcdddb7bac7498,0xa9538c49b36b61b496,0x47011500b08b44deab,0xc65778db23620423f1,0x14dfa21e7765b86ec8,0x374aa761287b29e3f2,0x436a6c598fc93b4dee,0x64463fd64b32165553,0x3b6bcd851d0455049b,0xe9365d0fcebd8acecf,0x91be5576c3f90d51bd,0x3c99d3408033f583fd,0x6cc7f9da53127a79db,0xb1804000670434abc,0xf1f2362822b016189e,0x65705ec054704f889,0x8cda1948ee5fb268b,0x1fe493ccdee345900e,0xc949ab666cf9a63586,0xc6905dee3b56493298,0x8ad29b24d19fb6b6ee,0xe79b201c027191b2d6,0x2f641b181478115c8,0xb6e653ba39e345c31a,0x7c886239d622d119a5,0x551f73464c8d8e3b92,0x4008b808b612445a08,0xbdc0bdb032c8d900a,0xab97755bbdcd1a0c6a,0x1b242111ca99cab71b,0x108c52abdee68d839,0xfab5bf756cfb866809,0x41174114e491b47371,0xe063585ee991b28148,0x117800e08e9423ee68,0x28fee68e85ef191b2c,0x7d1326634f8b201c19,0x308a4408be10948fb5,0x7b179214d794721b92,0x2e1cbd73bfa622ead9,0x55f872a652a418ab,0x8b80346a3660291823,0xf1f62d6c82e491ba56,0xa8034157e45b295954,0x88cb0fd3b124461325,0x59236c9a96249666b2,0xffa2136d998c8993f4,0x6b356553dc33b67794,0x4291188000094c4919,0x9b0c6e4993c8d1e04a,0xce17a51ea999b3b6cf,0xd69a118801d81e98b,0x2c532500ec08c48f24,0x200ed00ec08c48fcc,0x657e4a88c85b900ec0,0x2f90116801d91ea807,0x41eca54804d384930,0x8641e999b87b1e4220,0xa443430af4a1e00d09,0x54ce9003f6d2a3cf72,0xcfbc7905076fa44fa0,0x75801d420ed2a4874d,0x549f315a711940b180,0xe97bf1e32c027c8f72,0x397c997b1f5f11d48d,0xdf64c98bbefc41ee57,0x372efd7fdda9bcf868,0x57a96e4c863cfaf3d2,0xe2fb270c687a4950fa,0x294ef7a4f869ff]) (by decide+kernel)
def stopd8_15:=stops 56 [0xca17e50a0e5f83447f,0x7f280b52fc4e63f89c,0xe80a17e935285f82d4,0x5285f82285f8354a17,0xa17e51117e50b17e0a,0x5f94f85f8634a17e68,0x5f80284f80285f94bc,0xe50213e50217e0fd28,0x9391fc75a3f9406697,0xc88a3fa3cc7f15a8fe,0x427c28a58bf041452f,0x2fcd263f8f347f0a28,0xf4058bf400a52fd002,0xf41f09f40689f4088b,0x82f97e1691fd005a4b,0x8c5fa0084fa0004fa0,0xf91fd00be4bf8c3fa0,0x52e3b9a547f1388fe2,0x63f94847fa83bd41fc,0x201fc16]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 995 357 [0x1c075c4ad411902f65,0x4343249c22d01b340b,0x8840684ad83e8c3c0,0xf9373ebc42d44ebf94,0xb50ac2be80c86e9abe,0xec4ae84ae44ae04adc,0x4afc4af84af44af04a,0xc23d4b044b0000ec8f,0x81bdf4b100f4d2c312,0xa58a2588668f216a4f,0x396a58c23c820465a9,0x2ca3bfee9648964096,0x4b3447944b304b2c4d,0x94409046884b3c4b38,0xd312d212d1134b4047,0x23a68fc1ea59a143d2,0xfa5aa652cc12cb12d4,0x9829544a702c23a13e,0xbbbfb9f5e1f947b94a,0xc6154ae04adcb4fca0,0xc39602c801d812d012,0x1b38149411984b58af,0x401a3d2a4c26a420fc,0x255625ae1d6a1b041,0x4104094afa0367ba5b,0xf696d096c86fdfc974,0xc0dd2db3bf946c8b4d,0xe810854b7446bcb52d,0x3b12df3be96f08cc9e,0xe059225a22a85b0ac2,0xa3d9f5e7bef5faf8d9,0x93dd2b212e112e0001,0xb1c4a5722a6f7cdd19,0xd023c12e312e2335f4,0xf8fd1e612a70a56129,0x1542dc4b94f52e42de,0xb2807644b484cdd2ba,0x9409aa092812e62bf0,0x633fdd2e71df401a0a,0x33df4d27d11e60dd02,0x4bac4ba84d2e912e8,0xfee9771edb94bb44bb,0x7809a5762b9a5de67b,0x9bed2f23d4bc4b6be9,0x5e824fc57d3df4bccc,0xca55014ae253c047a2,0x925a6fefdf4af042e0,0x859603b425a6259c25,0x368897b097a801d95f,0xa84d58494802704200,0x5fa5f07a97b800d054,0x937f74b0cf73ca7840,0x780976097c89da96a1,0x1f094d097d897d06e9,0x3b29602a53e5a02701,0x2b41542e44ab4ca552,0x5a6259c25f877d2bd1,0x98058803b61009c27a,0x25fc25fa0a4c08ce05,0x5810820da40da025fe,0x260019621880152c13,0x3e1d6c1b0c26042602,0x2606220a20f2204e20,0x44c1c4c18ca60a2608,0x66c4bec4be84b884b6,0x134c2000004724b734,0x698489a59477fdd19b,0xe84bd04ba48e95f0ae,0x2c8f9a6145b94bec4b,0x4be84c384c344c304c,0x644a8008fc46684bec,0x4afcce85d194aa829,0x49c11a00b340770000,0x506652a5c26b41b4c1,0x7994b8c4b68ca0f420,0x2008cd1df4c404ca98,0x4678da8059c2a85d81,0x484c44210cc8dae08d,0xc46a23ea98981c74c,0xbba422036c194c50f7,0xca62e08d6262c262a7,0x3300e055318331fdc3,0x4c50cfdc34c64b46d7,0x4001c098511d31a15,0x4c6cf72da36c823600,0x8e01cb898885a61447,0xa9898422836d023689,0x98a098f898f098e85c,0xd4c80b531b3298a8ee,0xad54c8cca644153212,0x85194c58ce36d89890,0x90c8dba08dc5a99009,0x699389930992894c,0x2cf01dd132913aa65,0xdf05290470132a0398,0x6b8097c2d324084806,0x3280c6e0be23d2a602,0x9132d132c132b0a741,0x27f11ea1106102e102,0x378e9980997899705d,0x899a0999894cc84cc4,0x97099c099b899b099a,0x87e099d899d099c89,0x3299f899f099e899e,0x99c0aa4df65d34012d,0x154d08378e9a089978,0x84d144d10f534303c7,0xd244d204d1c4cb84d1,0xa609a586e9a509cc74,0x84248370016800ef09,0x32a6426bc098056992,0x134e134d132e2daf56,0x52135110fd1350134f,0xfbca5a226a82535313,0xd5c8e9a389ab09aa86,0x44077c4d604d344fb4,0x1326084a06e13dc70b,0xc2f8c34a9a09b00261,0x107102f1540a8f731b,0x9135a1359128011eb1,0x23a5a426b62534e133,0x134f133a11ec1dd35c,0x1e0154d03023a535d,0x88f69af0988dc242d2,0x731c02f90343212c1b,0x331287c08158aa6be4,0x9a8099d86eaa6c0653,0x8e9b209b189b109b08,0x8e205a603c22533f14,0x10ed327084c06e3238,0x69085f2854d84d8813,0x9ef1d253a8994872e8,0xb2896a094088f688f3,0x1fc2a9b089a8899e09,0x4d9c4b4cca38e26cc2,0x82267a23dc20647bc7,0x6833a6c426b026a426,0x474dac4da84e536913,0xb5007884fca3e223de,0xb4d69b6036e8911c80,0x1b904dc04dbc4db84d,0x32f982a7026c82134,0x869109b989b906d371,0xb10331272f872f0691,0x8f4094109ba11cdd07,0x60965894108f808f48,0x267c26ea2a99989e96,0xba26b626a826a6267e,0x6811c713e3a38e1ba6,0x1f22bd1a223a536913,0x1fdd377158e1a6ec65,0x12d5326920ad22399,0xf0109e646e70476134,0xa6f826f626f426f226,0x6e81dd37e13ea9be81,0x37f3dce610d2608500,0x476138102d53dd3801,0xa5608f008ee270424,0x85f401a70610a20dd2,0x82a7310693863905f4,0x1c4e18ca70a2708206,0x2c4e284e244e20374e,0x4e3801104e344e304e,0x4e444e400b58f74e3c,0xa04e4c4e4821481ba8,0x4e544e5040d0398c34,0x644e6001104e5c4e58,0xcd191bac14b011e44e,0x239b8fd54e6ccfb869,0x52d047a02d73dd24a,0x41bb04e74b46e7139c,0x206a0652a74214c1bb,0x8aa70a273c23ec23ec,0xfbe9d109d089d009cf,0xd2097e09d191d2fc0d,0xe99789a388fc09d289,0x1946883f148]) (by decide+kernel)
def stopd8_16:=stops 56 [0x5c2fc14b70bf0570bf,0x5c27c05c27d15c2fcb,0x1847f4a08fe3471fc2,0x6a97e5151fe0c63fc,0xf8357e13e0d52c5f82,0x9217e09917e0d5084,0x2208bf040cb2fd20fe,0xa5f829c7f040a72fc2,0xda045f820a197e083c,0xc1642fc1051cbfb43f,0x5f961fc1162dc1162f,0x21e3f843c117e081ee,0x825f82fc7f040bf2fc,0xf9a045f8294116e082,0xf80044f80045f82f85,0x8213e08217e0fd045,0xd31fc48e3f8206697e,0x42fc14a009f0e98fe3,0xe16717c14a109f0528,0x9b2c5f8e9c5f1d38f,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 1466 4984 [0x409d389d309be84597,0x329c489c40ee9c289d,0x901cc816c0c593a1,0xa03770297023d89d48,0xa756275407ca54f042,0xda9d689d60bff685ca,0x6c89d706e9c50a9495,0x653b02d8e00909d781,0x244b64e304e2c7729,0x16d11cb9ba76427620,0xa78f95b4ecc4aa3778,0x3b4001213a2329c68a,0xb617374ed84ed4287d,0x76e303ca953e08f805,0x138e137f137e09da7a,0xb700000203b31d398,0x54027da37811d511f4,0xba7582ffc9dc0ac729,0x4e644e3c4e00ce9971,0x5fbb44e8e9d289d219,0x774653b913b72d4eb4,0x3bd23a778277610aa2,0x80663ea9df81a77c65,0xc2003813c1003823a7,0xb277e2776171d3c313,0x7342784653c513c41a,0xe90ac0de208fc278c0,0x13c813c70bce9c5f51,0xcb03c813ca13c913c7,0xf1c4f384f344f30f53,0x9e1935a34ef04f3c4,0x227a0278e5a42b8379,0xfd3d213d013c923a7a,0x3d513d40b4f4c033c6,0x16e89ec05d3d713d61,0xc89ed031b031a89ec8,0xa4125427b62a1ed01e,0x17e627ba27b806f227,0xc227c027be27bc18e8,0x7873627c44d1da1f27,0xe27cc27ca27c827c61,0x7a427d227d027c427c,0x3eb0ba7d4160680dfa,0x13ed15cfe53ec02df1,0x7913d202e2016a092d,0x70006f30486047f03,0x750bf413ef13ee092f,0x93f313f213f113f00c,0x3f613f513f4267ed0b,0x413fa13f913f813f71,0x40de46fd3fc13fb13f,0x50004ffc4ff82c34ff,0x10500c0b8050085004,0xd406155014cfb7f950,0x2e3016b140814070d,0x42c9b3093006050368,0x8732869499f2fac2a9,0x3a9d397769c7bd0772,0x52526c0c5371f1cbdf,0x2814281227ea278c27,0x1e281c281a28182816,0x37ea0885819e282028,0xd801a2282828262824,0xa60090e27dc27b802,0xba82c282a10c00e02,0xed0cec14180aa11417,0x6854b9e0b9d14190c,0x415355070506c3dd45,0xdda0f7a53998366c0d,0x507c50787541d13cc,0xd141c141b0aa60b508,0x4210f7b0d2a0bf70be,0x6a1185e65ed0394221,0x5f601f0e02281a82c4,0x9450905731bb97ec16,0x1514270b0340509850,0xcea5518a1405cb7014,0x5e0f7814291532c877,0x531048813ef13dd00,0x4d4aa70a1708610702,0x2fb850ac50a82c3505,0x343adc34ac32cc2fe0,0x13cc9d9ff7a53df03c,0x350bc50b850b47542c,0x7855dcb8a143114300,0x3a45b8ad389007a501,0xa787075c065a019430,0x50d050cc50c8505829,0xe065b805d4360b50d4,0x86e192619241d301d2,0xd07338a158a150aa,0x64731f67dca1c8a1c0,0x2cba876287407c3808,0x3de02e4143d143c1bf,0x207030532048913f01,0x9715440143f143e086,0x7783cf4f3d5c7d79d,0x82288628842aa209e,0xdf144514440dd39ef0,0x460533048a13f123d3,0x13d218c1c100b7c2d4,0x4470c760bf91438142,0xa240a218a2105caa31,0x4e3d317679dd8f591c,0x14bce9f2890765d30f,0x2c4d44a144913aa28b,0x77cf395ecf944c3351,0x2432892289c26a2699,0x5b48ff54511450144f,0xb20de805c028a47b0,0x9d3ae436700f866879,0x9717b238faf2d1eec3,0x655f1b93ab2831a3ce,0xbe53d9a8a8289428a6,0xe28ac28aa1bab997cb,0x516851642cba8b028a,0x6669e9cf9df66e514c,0x5fa7c028ba28b828b6,0x20382829a024589f91,0xca2f8a2f05c01a0a43,0xc01ba67b149d3074e1,0x508a310585ba28c228,0x1902ea298a240a3185,0x67a9ae51943138c5e5,0xc205ca03cc4765198a,0xc0a6a091827e647a7,0xfd0a1c8a111e90ca0e,0xe28bc591ca24063b85,0x672cbecebabf9df28b,0x46a14693351a0b1b94,0x3685e546c146b14671,0x1c42ea380a378a370a,0x39b147414731472155,0xc637b0ee24089fa8ac,0xea2b37f3bd8dca2516,0xc99ca8f028ee28ec28,0x5aeea3e0a3d8a3d0a3,0x700dee27e827c405cc,0x994671449232926211,0x3f8a3f0a3e8ee9e393,0x6bb62e0f201d0a400a,0x772807447520477f7d,0x20c52086fcbcab35a3,0xe0e091a27ec574f8c5,0xc290a2908126410cc0,0x70bfb142c03a83a290,0x144b12a4485d488148,0x161ba9144c697f9468,0x291c28fa291a291829,0xee27c8292028fa291e,0x10ce0e100a6c091c27,0x8f017f83a49685a922,0x8bcbdd9c71ef029241,0x1c2aa3a8a3f0a49921,0x28fc292a2928291e29,0x85264ca930292e292c,0x4526c5250522877526,0x87752785274527051d,0x5d4a00f75149f0b24a,0x290528c52888eca508,0xc4fe04f94526c52505,0x2e421a01c2414dc123,0xcdf8c790bfd1d24cc2,0xa3b0a3f89e412da5de,0xf8a538a530a528a4a0,0x2852a852a452a0cea3,0x8a5605a9566751d852,0x30ef9526c2ea570a56,0xa41c2812404fe4ae9f,0x497fc285a07507821,0x4a5148025ce51a4513,0xb9cb54af148014a61,0xaa58191bd44fe84f9c,0x4289c654b123292682,0x2d052cc5623296428d,0xb50240e70529c52545,0x5086a070b048214b50,0xbef14b614320b71093,0x1752e052dcb1794540,0x5274526086d3772972,0x195270525851dc5228,0x5d8a3b8a468a460a5d,0x28a038b976a161fa8a,0x418a0501ce8a451952,0x7e03a49b0435838602,0x1e0525c51e084d36f1,0xb1244502c0e7852f05,0x1681be452f852f46fc,0x1981f2dc824dc011c2,0x9822980297e165ff8a,0x6ffff1e2a1d761b3e2,0x618a6112df589ca2a8,0xef94eb080c953102ea,0xa540a4f0a4c86ea450,0x38a630a628a458a558,0xf380b7002380690a6,0x609fd81cf89f401740,0xa64029c024902420a0,0x3237d037c0a650a648,0xea0aa80a1c09b7085b,0x170ed4250b73141f0a,0x60005f88a1d0a1a0a,0x668a660a65865a863d,0x75d06d006960a670a,0xa2b0a2809ea22075e,0x66ddd7f587ca358a30,0x9a229a0299e4b5d367,0x47c7bf3a1ce8f29a42,0xa2956295029a829a61,0x9ae298e298c29ac29a,0x60a720926281a07402,0x7b35364d4b5360c8df,0x5260554da325e59ecd,0x14db0b1978535c5314,0x4159ca6e85d4dc0cfc,0x7c5378522855de3a91,0x901d0995290528c53,0x37e829d024a0a0700,0xfba49c0026045d042e,0xe3c583ba031ec30040,0x5c6963b34e37f57bfe,0xea480ae53c913ad1fb,0xd9952bc52a43752688,0x80531c531852f0cea5,0x538c53885384013053,0xa0539c539853945390,0x53ac53a852a453a453,0xed14ec14a923a92067,0x14ef14c714c614ee14,0xe902e901e8016f00d3,0x485140f13fc03a213,0xa646fe06fc053b0495,0x5d61552143a137010b,0xbc0fa84c16e828401,0x30082fc850ec50d45,0x1143af434b432d831f,0x1b05184515c5144375,0x57e9afb33eebbac2e5,0x853c453c02ca2e73fa,0x53bcca9e829e61753c,0xfc1258504000480e8c,0xf28b01b9d7c07f51b,0x5d429ea7b0d32b72b6,0x16cb66ead5c80b63b8,0x774ebc55ceeb7f790,0x90353e053dc53d852c,0xf406eaaefe9417114f,0x2bb95da2a1fcbb9ba9,0xa3d53f053ec554b11d,0xab6e7dddc353f4b42e,0x3d85d603d402e4479b,0x9a55504dd1e87e470d,0x7f8a7f0aa96465ddd2,0xa9f615da9ec05d85aa,0x404197c5400ca9fc27,0x9ee2a062a042a99635,0xfac61f7493a1580242,0x145410378f9b5db666,0x20573aa0e2a0c16354,0x4853e00bb4542454,0xd432a7f86e1f53f0,0x1dc2ee01eb0173007e,0xaab0a1f09bb23e470e,0x1e7338ebf0d2f0aee0,0x23878ef1c03800380a,0xa858a85192838d303,0x870a3c8a368a868a86,0x5e05aa888a880a878a,0x24b849e8a807407360,94]) (by decide+kernel)
def stopd8_17:=stops 56 [0xcb17e6992c5f826c7f,0x62ed5162fc3063f860,0x14258bf543daa1fd51,0x43f82847b050962ec,0xc7f0459627c11658bf,0xb17f0651fc1162f822,0x1162df80bfc0b13fc0,0x162fcb7c2fcd162fd,0xb0427cb042fc01627c,0x82c47f1e48fa0db1fc,0xf8338fe14b1fc1623e,0x1042fc1fa88bf00889,0x1628fe1071fd10427d,0xe0fe14f1ee70f7387f,0xfcd0427da0fe39f1ff,0x4fa53c7f4a68fe94b1,0x24e3f8634213e18d00,0xc1ac7f8348fe8ff1fc,0x126e3f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 1102 5394 [0xb201d0df905e210879,0x796f90eb805d423754,0xfb7475db377dfc5e7e,0x93dc557299cb373a9c,0x1c3e580341143c9088,0x2d388a5ee404323564,0xd820d3c6aab2174a8e,0x83748bc1389307a505,0x534cb703f92db454dc,0xa268fc90ba256f173c,0x1790ac8732cb8bee22,0x7b391292be38d01780,0xae65579b90b6164e,0x5a7181dee75f44592b,0x2f41c6caf893215a22,0x7723fd1c90c6524f82,0x2f1082f3005701ed01,0x88026f4f43f23881ec,0x974a687c32bc02ab02,0x4084e2390c62be7e81,0x3ee85bb989e7dba18e,0x199c6feabef9373ebc,0x2b806a84398a6607,0x7c647112be24d020bc,0x641970180608927e11,0x1f021e341dd21d801a,0x8a042729c54871f52,0x682c66c908899fc6df,0xbd02576924ba5640,0x25400821224e2a51c7,0xa199b486cb0fd07f2,0x20824d856909c9c811,0x218ca4a0045f838e80,0x4323890020824e039,0x65dbf113b7bdcd330c,0xa3ba99c196e012d01,0x21fc5cedc15c9a6818,0x9f623b9f5e1f94202c,0x63638dcc7e86fbc9ec,0xb663fd46c917c4ef73,0x8ac8c0071e0953c398,0xcaf439d6c649e844a0,0xacb64f2e1ce4a9435c,0xc75a3d789336674d15,0xa391c7cce24e817a96,0xf672c9f9c39144ac8c,0x603191c4cce24f0462,0x3447ef525c896069a8,0x278f1abdee5900e08e,0x92fda1b4e60f89abe7,0x9420958e407d1baa6d,0xd8d806c3398afad28c,0x71c642d01a234f6a8,0x5127c0bd8b4f3e22c8,0xd6324896919487211,0x2f701ee0179006c0,0xa2209be23e471404a,0x360cb90c070af10aad,0xef0b912e0fd10ec10d,0x3185cef900e040ba97,0x50be0b55aa674d39af,0xd60f24cc53d1949431,0xa029672cf5a6b17185,0xc7ff199dd45d8cb21,0x1021b01c8801e827a2,0x2ce44bc2b44c082325,0xb187ec20fc482f0e6,0xe3600480f2841f90fd,0xbc6e7d97b4361fc3ee,0x251421b41c8c2ccaa0,0xa03546c6d92417a2ee,0x50403a15f57b63ccbd,0x24ad13b0818c946071,0x3476b6da99de4b31a7,0xbe4b7f3112fc9593db,0x323194716085512840,0x9809af6b8851300ec3,0x4654b237d607116321,0x38de03663f87fa3002,0xc9471591820e2e4733,0x4db394655c1e8ffad8,0x9c84b192b224b8b374,0x6d8c1ff4c009049b25,0xe8b55983cd98de3358,0x1312328e306712880b,0x70bec237f76e3e1965,0x945b375404a1bf27,0xfd937e12920c3205f8,0xc7c18a9cd01a6e3bc7,0x639df588bcfd8af7cb,0xa505ec020820c6bfee,0xb719773720dd555bbf,0xb483b95e614462a6e5,0x2080c5d29e3c1d881,0x1b81c90770bf407c02,0xb88b950da40494a152,0x4e953ac8ec8bba1efc,0xbf807c405f08ff445f,0xf21bc1c94770bec20,0xeee9d8a1b4a1a1f0fd,0xb01f8e963afcefdb92,0x146762ee6ea9f5e64f,0x35c30793c69ab2883,0xc98128c0bfc482fa5b,0x69c060505570512991,0xb44db3d9dc89987630,0x7d3eb6c84a40bcece6,0x6c66123e74d289a0ac,0xb3002464554d31f4e5,0x5291f39dfc6f14e87c,0x790860584a5803202,0x39f2fef4b9c89a87c2,0x8db1f642c222220320,0x2017e00d80e9e20c4d,0x826472704a6030001f,0x181815e8155e144c13,0xef2372226c1d8e1a72,0x2a0804d030106b8656,0x10e407c203000e47,0x226e1cd61a74181a00,0x219479ec88f5c1dd5f,0xaa25380c091cb25d98,0x47d514e34dbe0cba15,0x10bd860400e803e81,0xa2709c30873072b03,0xa854fd20334af60ab0,0x1ee5ed0fbb0e46ec43,0xee8ec926a322bc7e29,0x25400c1003a006c851,0x2ec30388e43a039602,0xb2439b036fc34f0113,0x27b908dc64778a75e3,0xa7a181e10ea0e5a095,0x8196947c0c90f1cda1,0x70fe438cb1f2425501,0xc91f472c9ba2702b6c,0x203403950401c0aa81,0xa3a83c4381f1088864,0xc18034006d001c0d9,0xb03970255818200fa8,0x558851484e204a6043,0xe063e86090608057b8,0x765073706e0069f065,0xe089d889c882507e98,0xfd497607db0f79dc8d,0x310d9b3ef6e0caf72b,0x9782560a1863e37c23,0xf8304c304448c43b83,0x518ab21639bc34fc31,0x3779fc89e089d08258,0x47311df93269ce9b38,0x1ccc2ce0fcee41bb96,0xd1ce21a823b2a21e8,0xd9f28f70527e0dde7f,0x41cd011cc4277c8ae3,0xd42083221f021ec1cd,0xec3fbd8ec4b884e720,0xc832ccd55253c51d28,0x188f0e6c475fb9d]) (by decide+kernel)
def stopd8_18:=stops 56 [0xc07c27c4063fc1b47f,0xf1de8fe2411fc27c27,0x84fe01fccee3f88547,0x1fe40fa207e103fde0,0x21ecc0f6607f883ec4,0xf83f4013e107f843fd,0xfb004f00084780084,0x20013e00413c00413e,0x2213a02213f20013b,0x2913e60013660013e,0x844f8424013e029136,0xcd2e3f8f3c7f082f80,0xe8fe0fd08e97e3c31f,0x1fa109f07ec1bcbf08,0x85dc7f1618fe0e51fc,0xd60feb0217e173085f,0x10a4f8334213e0fd1f,0xe1053e4f8394213e10,0xc3c213]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 1035 5632 [0x87e073809de396432,0x711ce61a86107ac94d,0x3b0fdc18f54762bdef,0x32adf21fc27976c,0x4e740d44087f073904,0xb9296b31ddf1aef8f8,0xc14f655c322339553,0x87701a88e391cf0277,0x97b39d835140000220,0xe57c91cb24ee0c2841,0x92430601f708a6e18e,0xe30441839e8ee1829e,0x9263f13df6f0655904,0xee1839693bc7c93b3e,0x90ddcb1c0120b239f0,0x1c0ef1cb26eef1c3f,0x400fc00c30035806d8,0x3a0039f8ee239e0418,0x28ac271c8e44284420,0x83b887c8322be82acc,0xd981cee1b881a8e182,0xc8df089e999f089b91,0xc01c09d7665dcc77f9,0xbecfd1262cd9ca3a75,0xd480c150886074113,0x70cb32efef913e0e78,0xc3bf2544ae2d86120d,0x4af030a01fa018800d,0x60b000011c7cd06400,0xaf7fbc8a0873c86a48,0xf11111146c55f2dbd9,0x1604e411c8eb07cd3b,0x65f060b857e055a05,0xea0766873d06e386a5,0x7751c91708df88a107,0x2866b25cc5b72f1da0,0x28e5b72f1da07245e2,0xc4803391ccfb0843,0xafd0a2d15aa2580000,0x79b91cece0dc80cbf0,0x11019c0ca3eabdf1a,0x603f61e6e473d7c372,0xfaa110e0e840962061,0x1dd8f2460238022881,0x9e03f8117dcbff69,0x3090888807433d8618,0x34afe0ab50a2e09ca0,0x7d44704451454fd703,0x1d45727c7dffbb2e4,0x28d10974c8a0045ff3,0xc50027806e89e51cdf,0x688e244483a2025900,0x39ec3724352c330030,0x7426131b987e113b3c,0x9ef4b7177bc48fa96c,0xa6060d844503a28259,0x2b828e64f315c73e06,0xc596c0de23e5140031,0x94e088b0746030d120,0xd0dca0d4d0ab60a300,0xaeaed5b92310ed00e7,0x12d08f962f9a6e2713,0x1d14615c9472bb2cc7,0x19fa13b198c254729f,0x23896a0b5bdc2f1279,0x91d201d1c46cbd8038,0x32c799132a60e04461,0x66451c39f8353c3538,0xb3ebfdb0724645d651,0xc11c8d4e5593e653aa,0x4e588a4060e825b001,0x1aa04730782ae476,0x2468238422961fb01d,0xc069f327ddfebdde4f,0x6200a78d77606f8401,0xdf8cc613b2544b82d8,0xc818880ff00c680701,0x55d04e6044703a4825,0x3f643a0435448e60f8,0x93bcfe48d4470c4530,0xf88888b8636b99ae2d,0x5d851884e68444705d,0x5488e6610610058005,0x43f683b483a0837343,0xdc3bdbe48d84710453,0x4e791ddb9639b9a6e2,0x74186aa04612055e0,0x69f952769fb8f468a7,0x90ec1ff326a991c863,0x6c223c1d288e25d018,0xbe0e48dc4714453c3f,0x4d426213b39abe1dd3,0xc041d3c9d81be1d061,0x7689933f4764611855,0x3130a0c7003380708,0x51901c9d015c7544bb,0x99862a6128580855e8,0xd081b9c1aaa6bb51dd,0x4266c791501529da61,0x6e70455a3908880ce1,0x825e018a0100047420,0xe308a887ee044803a5,0xe7375dc377e5c91c08,0x402009e1b03888ec7,0x74c23897a062c062a,0xe0a3309d1031004891,0xe850d560c260b020ab,0x1d152127ef055c0ec8,0xebc91d091c88e4049f,0x41201cdf71711dc4f7,0xe716523911c7253229,0xe25f00c7802780719d,0x3310309c122481d348,0x113b503a18373c355c,0x4741654a614239c6e2,0x1549d900de27a52e12,0x17006f00003a3ecc72,0xa09f68e9c47544bf03,0x4c553e39b54a55f851,0x9bb9ddcd7247613645,0x491d865a388880de27,0x983a7826000c800720,0x6e806ac06628614044,0xaec8bf3a9c76a87438,0xd400c60483225b0394,0xb21580146c3b222501,0x47811dac1d101ba21a,0x19757b3ba9c49fd172,0xfee45284f308c7625c,0x30632241922d81cc65,0x851b844a83a88e5a3,0x76b874486e906ad056,0xb3a7dd17247a13638c,0x356c30a400e08e59ec,0x589843a7c8cd87d999,0xe5d1e0ecb1f3ce9767,0x43b282f9ee8aa16193,0x504c4044c20735d937,0x15841964752053d04c,0xaa0426ae8640061606,0xf757c8ab88ab083008,0xf0b7662afb437cef0d,0xa200700990678acc7c,0x3f203c91f365cec70c,0x8c9f575f8cd803bac6,0x6eb72494651593e9eb,0xdd5e827adb18dc9172,0x5ceb76731ba3e4731,0x92089900da6b8c6372,0x129e1184112c0ea609,0xaf0641061786170419,0x3108ac85ee42274506,0x7771c92008ad88ad08,0x874735bb2acf5e1dad,0xe567a1de87bb3c81ca,0xc8070449d92ed9d90d,0xb8144ca0b390e56d62,0x63088fb08fa08738a2,0x6e4e79c8e7b3889806,0x8007047ce2671dd891,0x3a2dc9cf391cf670ea,0x8e8c0cfd0f6b0f6a0b,0x9ac018643b45bb57b3,0x8c746f7764d5f3390]) (by decide+kernel)
def stopd8_19:=stops 15 [0xc9f1618427c214c49f,0x2d49f0bb8427c20d3,0x7c202fc9f29a8427c2,0x427c241c49f0b9842,0xe4431fc6b63f8017d6,0x5947f15d8f]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 228 5842 [0x8e8d1d9e721e7010e7,0x1f398627d646ba37c3,0x467b57bf8d610c3333,0x7e6bd9b710e72100e0,0x48f75afa7248420c82,0x4e8f94578cfe87107c,0xba716747b946e7579f,0xf248620ca25a616e7d,0x4b3a7a3fca3f3adcfa,0x8c8ff5afaf7a5dea76,0xf46bd19f673638d9e6,0x6811320eaa1346cea3,0x88122be1d1c1ac4118,0x1d9c72fb73ebdea724,0xbb3b5451662ec77f1e,0x33c113382227888e22,0xd4130c4222681d581,0x13a3c358c321030d83,0x584458041984578211,0xe2cab3d1cbe2e49144,0xfd32e56ba04e81793d,0x4754c3709691da7c7e,0x9a331cfb2154fc9ac8,0x96c31a04300e080f91,0x5d23802400ba12a268,0x2f7cdc8b20a8000640,0x6e444d2019408364d0,0x431b02031a347cc0fc,0x4e983ab9ec31a3d2b,0xfba2c616558e686561,0x41952d81ce356823a3,0xc8eb009a609a206382,0x430e40f86561851c89,0x8b288b186e76c19359,0x34677fab92]) (by decide+kernel)
def stop_d_8:=((((stopd8_0++stopd8_1)++(stopd8_2++(stopd8_3++stopd8_4)))++((stopd8_5++stopd8_6)++(stopd8_7++(stopd8_8++stopd8_9))))++(((stopd8_10++stopd8_11)++(stopd8_12++(stopd8_13++stopd8_14)))++((stopd8_15++stopd8_16)++(stopd8_17++(stopd8_18++stopd8_19)))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 (LA stopl8_3 stopl8_4))) (LA (LA stopl8_5 stopl8_6) (LA stopl8_7 (LA stopl8_8 stopl8_9)))) (LA (LA (LA stopl8_10 stopl8_11) (LA stopl8_12 (LA stopl8_13 stopl8_14))) (LA (LA stopl8_15 stopl8_16) (LA stopl8_17 (LA stopl8_18 stopl8_19)))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:1079=stop_d_8.length:=by decide+kernel
def stop_d_9:=stops 52 [0xf1c3ff61fdd0ffe07f,0x7f143f861feb0fe407,0x4f8ffa07f703f83a4,0xb8fe487f06c8fef07f,0xae1fc11e3f82b47f1e,0x19d1ff30fe707f943f,0xc4923f82447f0678fe,0xfe1531fcf0fe0811f,0x3f82547f6c3fc01fc6,0xff707f403f85147f28,0x587f0528fe087f06a8,0xc1fc31a3f9a1fd10fe,0xfd1fc00be007fbc3ff,0x19a3f8417c20fe0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nl:=1079) (nx:=stop_x_8) (stoph 1605 147 [0x44008084638bb8fbeb,0x22efee5ac444440000,0x44444bf1100681118e,0x240f4711772d7f1bdc,0xae337b908888897e42,0xedd8a0e18e2222ee43,0x4ee42222222222223e,0x444456310fb90ebdcc,0x8888888bb9a3c4231c,0xf71d67773b90888888,0x2222a88913c79f4721,0xf72111d65b70a07c22,0x4231c45dca630f5621,0x444444444444bb237c,0x258cbb64ff8444444,0x71772f6c45370fb8eb,0x44465b15dca7f0888c,0x5adbd1c44444444444,0x55200005cb885dfdc7,0x7b8bdcb5a57d1c8444,0x5e16ec39d85dc8aee3,0x6bf7111111118ed598,0xbdb147c62f1ebc2caf,0xe422221eb8e22ee519,0x8bb9089362f7d64226,0x41fb96b5c388444463,0x44e56f974e18e422ee,0xfd18a9e3478f3e48f9,0xefac44444444443d7e,0x6f83211371118e22ef,0x7cc17337c22f5716b6,0x137c6873ba35ca572d,0x8c7211162c3efa1bdb,0x2222222222ee71af30,0xe2a947211f777d6222,0x2fdccff4721f721d6e,0x222221939ca99fc827,0x77257a390916f72d62,0x9c3adefe0c44444bf2,0x572d7ccd7377ce9f3d,0xee25c7199c75f241ca,0x44231c5dca9b1107c3,0xed622222222222239,0xe4223ee592134dad8a,0xb0258c90c72166c42e,0x23388bde1f7278c18e,0xf40dd3c70888c71772,0x917ecad7ccaf36dcf2,0x6d6188fe3138e1e40f,0xfb96b2111111111119,0x44444bf32d1c93b13b,0x55fe64f9dee2d71c44,0x26d6222aeb0c85dfdc,0x698845dc8447dc463b,0x6c7219c5ef1cb5cffc,0x509dac6730915c2ee4,0x6c1736dcf0f403d35f,0x7b8eb111118f29b8b0,0xbf71115401a2390bb9,0x331ce673bc2fd24716,0x42231c470b147c79f1,0xef29f7bd1bd77f54dc,0x72a3cb9f2ad273b1c4,0xcb6f625f8b1e2d629a,0x31c844447a9333f656,0x1014711f71d6ee42,0x90bc63f000037bcf8f,0x710807c50dc42a8fb,0x8c721111f77721d64b,0xfd557583c01f16d710,0xdf3add0574afd43750,0xf9c9972cfcc2734dcd,0xbb3113c4f718fc7071,0xb888888888c76acdbd,0xa4ce9aba99e1d0fb5f,0x93948e5f7885e9e877,0x46534721772d38f6e4,0xef7b97b54ebfb88444,0x77c398b7a5ce9ebaa9,0xabf319cd57399cf0f5,0x95fc82f245c99f283c,0x37f626389fe265fb58,0x8851361a1fa52d65b8,0x2231c844445e33b888,0x70010147111771d7ee,0x5f78000332af509d51,0x2efe11111f74af959e,0xd9a310eb272f88403b,0x6397b90bb96c6228cc,0xec4fb29e00ecd0b884,0xba70ea7fabdebb3aed,0xee7b39fce83ba23e8f,0x93974e60f998e7379c,0xdee3c7906e4c3946e5,0x25f898e2bf8bee35f8,0x4444db3e67eda1883e,0xeea03acde2d71c4444,0x177f745f957e6a78a4,0xab6eb4fb03ecab8551,0xbd0a7629daca54ea1b,0xf123bcaef319cd7f3c,0xec40f139c57f161cf7,0x711118fee659a3566a,0xebf7150d4188448de7,0xdd6775d7d8df088bb8,0xa7347ce373f9d36753,0xe3888c7d8c62f269cb,0x7551cadebc42ef143a,0xcc51727dcbf73a1d3b,0xdb4737fc0f08fbba6e,0xf5d7df0e2fc594f6a3,0xf4f9d56f55dd6ff3bd,0xbd15747bd2874cbd3d,0x76f887593dbc4ff741,0x974e6279abe6e79dae,0xe41791de497938e527,0x3838f2e30f847dc8f6,0x366621b89be2c78b2e,0x231c44831b664cdda5,0xddf2f73fc222315342,0x54b36473be8fdb7f70,0xa1ae8a7a46e967a6ce,0x23bc9af2bac94fe683,0x9ae97b4662f7bac577,0x708074675d9218e424,0x99884e3e11f71d6508,0x1d1de70888c77724ac,0xcbd99f6c9dc67747c0,0x3af511d4f7569d7275,0x3bfd07746dd22f4c5d,0xc9c72a1cacf2d7cde7,0x66f0c64f1c1c90f255,0x8445732f67ed25b036,0x7228dee23ac804a1dc,0xe1dcc775fc0251e474,0x3d4a72b6075e1d9ff6,0x47435d2174a3d37750,0x89cae72efcc5736bce,0x427145c6171abc7672,0xc0269e5f08e5556d8c,0x4ed0f8a3ee7dcdf765,0x57a72ea17a98eb13af,0x401d0f743fc5ae46e9,0x2be731fcdbf39bcf8f,0xc79f1e9c92f26dc5ee,0x21e8c467155c63f1bb,0xacbebef9dc9dcbb3e6,0xe48f199c4cb73a9dac,0x481c5af69eaa118e5e,0xdc94314c68e86717b9,0xaafac3eb5bb06ed5b9,0x8d5e40b9a0e77ba30e,0x238a3694d91883e26b,0xd47cdc2efee3ac806a,0xe7619dc7776dde6f00,0x6dd3074dfd46753fd6,0x84732bcd373a1cf274,0xcdc4507181c6df1e7c,0xfaef71dddb779bddff,0x7ab4eb7bb0ee101188,0xde8e3a62e9c7a8eea8,0xd7357ceaf3d3c43ae0,0xee286f2a5cb4f2fdcc,0x1fc547191c71f1f7c5,0x48319666d6989dfeb1,0xe6bbc2ef67bbffcb84,0x5d7d8df10c7d4fb69e,0xd22f4dfd3f7537d577,0xc7cfbf08c35d157475,0xa0729bcb07351cdcf3,0xfc6bf1e5c85708a37c,0x6d753a686d89b53096,0x2ddacb392f6c1dbb71,0xaf3b5c4ff746bd2876,0xb6b11e3dee5df247ca,0x46188b315167718ef5,0x2d70f71007069dcf41,0x26a8e2ee5ed8d1e2f7,0x2f3ec0fb32edb7b83e,0xa0ae907a5ceb6b8038,0xe60398ce6879afe737,0xf8bce31b902e4bb960,0xd45b8377625389de2b,0xe31d652cbd9c33d68e,0xcb18844444403805e8,0xf17bede030402a0256,0xad6ec4bb41edf3b92e,0xe98ba6bea5faa6eb0f,0x39dce81fa19e90ba50,0xae4f7964e5bf984e73,0xfd886e3578f7e44792,0xfee3ac805d23d66c0d,0x308017402a44a28c4e,0x6744e5795ef23bf0e0,0xd377535d54f58dd6cf,0xf281cc3f39fd0e748b,0x26c44f1b1c96]) stop_cfg stop_l_8 stop_n_8 rfl (by decide+kernel)
def stop_x_9:=toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:52=stop_d_9.length:=rfl
def stop_d_10:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=52) (nx:=stop_x_9) (stoph 28 147 [0x88888888888888cd62,0x108888888888]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18374724043691139626
def wit : Circuit := ⟨[⟨.and,[5,4]⟩,⟨.or,[1,4]⟩,⟨.and,[3,1]⟩,⟨.or,[8,6]⟩,⟨.and,[9,4]⟩,⟨.and,[7,2]⟩,⟨.not,[9]⟩,⟨.and,[12,0]⟩,⟨.and,[10,3]⟩,⟨.or,[14,13]⟩,⟨.not,[11]⟩,⟨.or,[6,16]⟩,⟨.and,[15,17]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 11) (p2 := 27) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128094__k13

theorem PEqualNP.Outside.V_meta_128094__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128094__k13.upper, PEqualNP.Outside.V_meta_128094__k13.lower⟩
