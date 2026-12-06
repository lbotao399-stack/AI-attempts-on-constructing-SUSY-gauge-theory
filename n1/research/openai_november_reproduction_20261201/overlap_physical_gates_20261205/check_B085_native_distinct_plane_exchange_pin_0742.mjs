// Finite-field replay of the exact distinct-plane exchange and Clifford contraction.
let checks=0;
for(const p of [1009,1013,1021]){
 const m=x=>((x%p)+p)%p, rt=Array.from({length:p},(_,i)=>i).find(i=>m(i*i)===p-1);
 const inv=x=>{for(let i=1;i<p;i++)if(m(x*i)===1)return i;throw Error("inv");};
 const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>m(f(i,j))));
 const add=(a,b)=>mat(a.length,(i,j)=>a[i][j]+b[i][j]),sc=(x,a)=>mat(a.length,(i,j)=>x*a[i][j]);
 const sub=(a,b)=>add(a,sc(-1,b)), tr=a=>m(a.reduce((s,r,i)=>s+r[i],0));
 const t=a=>mat(a.length,(i,j)=>a[j][i]), I=n=>mat(n,(i,j)=>+(i===j));
 const mul=(a,b)=>mat(a.length,(i,j)=>a[i].reduce((s,x,k)=>s+x*b[k][j],0));
 const mx=(...a)=>a.reduce(mul), C=(a,b)=>sub(mul(a,b),mul(b,a));
 const tensor=(a,b)=>mat(a.length*b.length,(i,j)=>a[Math.floor(i/b.length)][Math.floor(j/b.length)]*b[i%b.length][j%b.length]);
 const assert=(x,y)=>{if(JSON.stringify(x)!==JSON.stringify(y))throw Error("exchange");checks++;};
 const px=[[0,1],[1,0]], py=[[0,m(-rt)],[rt,0]], pz=[[1,0],[0,p-1]];
 const gam=[tensor(px,I(2)),tensor(py,I(2)),tensor(pz,px),tensor(pz,py)];
 for(let v=0;v<4;v++)for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)if(a!==v&&b!==v){
  const P=sc(rt,mul(gam[v],gam[a])), Q=sc(rt,mul(gam[v],gam[b])), blade=sc(rt,mul(P,Q));
  assert(mul(Q,P),sc(-1,mul(P,Q)));assert(mul(blade,blade),I(4));assert(tr(blade),0);
  for(let seed=1;seed<=12;seed++){
   const rand=(n,k)=>mat(n,(i,j)=>(13+seed*i*i+j*31+k*79+i*j*(k+seed))**2 % 997);
   const diag=(k,ii)=>mat(3,(i,j)=>i===j?(ii?inv(seed+k+i):seed+k+i):0);
   const W=diag(2,false), G=diag(5,false), Gi=diag(5,true), F=mul(W,G), R=mul(W,Gi);
   const B=add(rand(3,2),t(rand(3,2))), D=add(rand(3,3),t(rand(3,3)));
   const H=add(rand(3,4),t(rand(3,4))), J=add(rand(3,5),t(rand(3,5)));
   const Z=sub(mx(H,R,D),mx(J,R,B)), Zd=t(Z);
   const S=sc(inv(m(2*rt)),sub(Z,Zd)), K=sc(inv(2),add(Z,Zd));
   const left=sc(-rt,sub(mx(F,Z,R),mx(R,Zd,F)));
   assert(left,add(add(mx(F,S,R),mx(R,S,F)),sc(-rt,sub(mx(F,K,R),mx(R,K,F)))));
   assert(left,mx(W,add(sc(2,S),add(mx(Gi,C(G,C(G,S)),Gi),sc(-rt,mx(Gi,C(mul(G,G),K),Gi)))),W));
   const Reader=rand(4,6), Native=rand(3,7);
   const full=add(sub(tensor(mul(P,Q),mx(F,H,R,D,R)),tensor(mul(P,Q),mx(R,D,R,H,F))),sub(tensor(mul(Q,P),mx(F,J,R,B,R)),tensor(mul(Q,P),mx(R,B,R,J,F))));
   assert(tr(mul(tensor(Reader,Native),full)),m(tr(mul(Reader,blade))*tr(mul(Native,left))));
   const Z0=sub(mx(B,R,D),mx(D,R,B));assert(add(Z0,t(Z0)),mat(3,()=>0));
  }
 }
}
console.log(checks+" exact distinct-plane Clifford and ordered path checks passed.");
