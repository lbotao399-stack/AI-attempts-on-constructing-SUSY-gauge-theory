// Exact Majorana Pfaffian congruence and derivative contacts, including Grassmann auxiliary sources.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{x=m(x);if(!x)throw Error('zero');let r=1;for(let n=p-2;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),dg=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));
const add=(a,b,c=1)=>a.map((r,i)=>r.map((x,j)=>m(x+c*b[i][j]))),sc=(a,c)=>a.map(r=>r.map(x=>m(c*x)));
const mm=(...a)=>a.reduce((u,b)=>u.map(r=>tr(b).map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0)))));
const J=[[0,1],[-1,0]],C=[[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]],I=dg(1,1,1,1),Z=(n,k)=>Array.from({length:n},()=>Array(k).fill(0));
const ci=t=>[m(2*t*iv(1+t*t)),m((1-t*t)*iv(1+t*t))];
function pf(A){if(!A.length)return 1;let v=0;for(let j=1;j<A.length;j++){if(!A[0][j])continue;const ids=A.map((_,i)=>i).filter(i=>i!==0&&i!==j);v=m(v+(j%2?1:-1)*A[0][j]*pf(ids.map(i=>ids.map(k=>A[i][k]))));}return v;}
const mat=blocks=>blocks.flatMap((rs,i)=>rs[0].map((_,j)=>rs.flatMap(B=>B[j])));
const Anti=A=>sc(tr(A),-1),U=[[1,0],[0,1],[0,0],[0,0]];
let n=0;function eq(a,b){if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(m(a-b))throw Error('not equal '+[a,b,n]);n++;}
for(let u=2;u<=8;u++)for(let v=9;v<=14;v++)for(let h=2;h<=7;h++){
 const [s,c]=ci(h),Q=[[c,0,s,0],[0,c,0,s]],omega=iv(u+v),cb=iv(u+1),a=m(omega*omega*iv(cb));
 const d00=iv(u),d11=iv(v),d01=iv(h+v),D=[[d00,0,d01,0],[0,d00,0,d01],[d01,0,d11,0],[0,d01,0,d11]],Mr=dg(u,u,v,v),Rinv=dg(iv(u),iv(u),iv(v),iv(v)),M=add(I,mm(Mr,Mr),-1),K=sc(J,iv(cb));
 for(const tf of [0,1]){
  const Qpre=tf?mm(Q,Rinv):Q,P=mm(tr(Qpre),Qpre),A=add(D,P,a),B=mm(C,add(A,M)),W=mm(C,M),Aux=mm(C,add(M,I,-1)),
   X=sc(mm(tr(Qpre),J),-m(omega*iv(cb))),Y=sc(U,-1),H=add(mm(Mr,A,Mr),M),
   Xe=mm(Mr,X),Ye=mm(Rinv,Y),eta=mm(tr(U),C,mm(Rinv,Rinv),U);
  const ext=mat([[B,W,X,Y],[Anti(W),Aux,Z(4,2),Y],[Anti(X),Z(2,4),K,Z(2,2)],[Anti(Y),Anti(Y),Z(2,2),Z(2,2)]]);
  const small=mat([[mm(C,H),Xe,Ye],[Anti(Xe),K,Z(2,2)],[Anti(Ye),Z(2,2),eta]]);
  // Check each complete even selection of external rows, not only the top.
  for(let mask=0;mask<16;mask++){
   const rows=[0,1,2,3].filter(i=>mask&(1<<i));if(rows.length%2)continue;
   const e=[0,1,2,3,4,5,6,7,...rows.map(j=>8+j)],d=[0,1,2,3,...rows.map(j=>4+j)];
   eq(pf(ext.filter((r,i)=>e.includes(i)).map(r=>e.map(j=>r[j]))),m(pf(sc(C,-1))*pf(small.filter((r,i)=>d.includes(i)).map(r=>d.map(j=>r[j])))));
  }
  if(tf)eq(H,add(add(mm(Mr,D,Mr),M),mm(tr(Q),Q),a));
 }
 const f=dg(u,u,0,0),g=dg(0,0,v,v),A=add(D,mm(tr(Q),Q),a),fg=mm(f,g),Rs=sc(f,-iv(2)),Rt=sc(g,-iv(2)),Rst=sc(fg,-iv(4));
 eq(add(add(f,mm(Rs,A)),mm(A,Rs)),add(f,add(mm(f,A),mm(A,f)),-iv(2)));
 const mixed=add(add(mm(Rst,A),mm(A,Rst)),add(mm(Rs,A,Rt),mm(Rt,A,Rs)));
 const inner=add(mm(g,A),mm(A,g),-1),outer=add(mm(f,inner),mm(inner,f),-1);
 eq(mixed,sc(outer,-iv(4)));
 const Qf=mm(Q,f),Qg=mm(Q,g),Qfg=mm(Q,fg);
 eq(mm(Q,Rs),sc(Qf,-iv(2)));eq(mm(Q,Rt),sc(Qg,-iv(2)));eq(mm(Q,Rst),sc(Qfg,-iv(4)));
}
console.log(n+" exact full-source terminal Pfaffian, compensation, and local contact checks");
