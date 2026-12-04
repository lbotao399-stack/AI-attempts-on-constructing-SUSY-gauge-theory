import assert from "node:assert/strict";
let checks=0;
const ok=p=>{assert(p);checks++;};
const eq=(x,y)=>{assert.equal(x,y);checks++;};
const bits=x=>{let n=0;while(x){n+=x&1;x>>=1;}return n;};
const axes=[0,1,2,3], pairs=axes.flatMap(i=>axes.filter(j=>j>i).map(j=>[i,j]));
const mod=(n,N)=>(n+N)%N;
const idx=(p,N)=>p.reduceRight((x,i)=>N*x+i,0), coords=(x,N)=>axes.map(i=>Math.floor(x/N**i)%N);
for(let mask=0;mask<64;mask++){
 for(let s=0;s<16;s++){
  let rem=mask, ss=s;
  for(let a=0;a<3;a++){
   const star=pairs.reduce((m,p,i)=>p.includes(a)?(m|(1<<i)):m,0);
   const cut=rem&star, zk=rem&~star;
   eq(rem,cut^zk);eq(zk&star,0);ss|=1<<a;ok((s&ss)===s);rem=zk;
  }
  eq(rem,0);
 }
}
// Seam-indicator plaquette twist class: closed at each cube in Z2, flux through every
// parallel plane exactly the class bit; every class including non-coordinate-simple ones.
const N=3;
for(let mask=0;mask<64;mask++){
 const tw=(p,a,b)=>((mask>>pairs.findIndex(q=>q[0]===a&&q[1]===b))&1)*(p[a]===N-1&&p[b]===N-1?1:0);
 for(let k=0;k<N**4;k++){
  const x=coords(k,N);
  for(const [a,b,c] of [[0,1,2],[0,1,3],[0,2,3],[1,2,3]]){
   let sum=0;for(const [d,e,f] of [[a,b,c],[a,c,b],[b,c,a]]){
    const y=x.slice();y[f]=mod(y[f]+1,N);sum^=tw(x,d,e)^tw(y,d,e);
   }
   eq(sum,0);
  }
 }
 for(let i=0;i<6;i++){
  const [a,b]=pairs[i], s=axes.filter(k=>k!==a&&k!==b);
  for(let f=0;f<N;f++)for(let g=0;g<N;g++){
   let p=[0,0,0,0],sum=0;p[s[0]]=f;p[s[1]]=g;
   for(let x=0;x<N;x++)for(let y=0;y<N;y++){p[a]=x;p[b]=y;sum^=tw(p,a,b);}
   eq(sum,(mask>>i)&1);
  }
 }
}
// Arbitrary colored two-state onsite/nearest-neighbor blocks (not physical transfer data).
// Exact path traces for all 16 fermion seams agree below period, not claimed at winding order.
const pathTr=(spin,n,N)=>{
 const S=2*N**4;let tr=0n;
 for(let origin=0;origin<S;origin++){
  let q=new Map([[origin,1n]]);
  for(let t=0;t<n;t++){
   const Q=new Map();
   for(const [a,v] of q){
    const x=coords(a>>1,N), col=a&1;
    for(let d=-1;d<4;d++)for(const e of (d<0?[0]:[-1,1])){
     const y=x.slice();let seam=false;
     if(d>=0){const p=x[d]+e;y[d]=mod(p,N);seam=p!==y[d];}
     const sign=seam&&((spin>>d)&1)?-1n:1n;
     for(let j=0;j<2;j++){
      const b=2*idx(y,N)+j,w=BigInt(1+(5*a+b+col+3*d+9*e+10)%11);
      Q.set(b,(Q.get(b)??0n)+v*w*sign);
     }
    }
   }
   q=Q;
  }
  tr+=q.get(origin)??0n;
 }
 return tr;
};
const base=[0,1,2,3].map(n=>pathTr(0,n,N));
for(let s=0;s<16;s++)for(let n=0;n<N;n++)eq(pathTr(s,n,N),base[n]);
ok(pathTr(1,N,N)!==base[N]);
// Static spatial twist toggles only strictly positive diagonal multiplication in a
// finite toy kernel; positive K has a non-diagonal rooted factor, commutes with
// closed center cocycle R and independent fermion parity. All four trace characters.
const rows=4;
const mul=(A,B)=>A.map(r=>Array.from({length:rows},(_,j)=>r.reduce((z,v,k)=>z+v*B[k][j],0n)));
const eye=Array.from({length:rows},(_,i)=>Array.from({length:rows},(_,j)=>BigInt(i===j)));
for(let trial=1;trial<=12;trial++){
 const W=Array.from({length:rows},(_,i)=>BigInt(trial+2*(i>>1)+1));
 const B=eye.map((r,i)=>r.map((v,j)=>3n*v+BigInt((i>>1)===(j>>1))));
 const K=mul(B,B), T=K.map((r,i)=>r.map((v,j)=>v*W[i]*W[j]));
 const U=eye.map((r,i)=>r.map((v,j)=>eye[i^1][j]));
 const P=eye.map((r,i)=>r.map((v,j)=>(i>>1)?-v:v));
 let X=eye;
 for(let n=1;n<=8;n++){
  X=mul(X,T);const tr=A=>A.reduce((s,r,i)=>s+r[i],0n);
  const Z=tr(X);ok(Z>0n);
  for(const Y of [U,P,mul(U,P)]){const s=tr(mul(X,Y));ok(-Z<=s&&s<=Z);}
  eq(tr(mul(T,U)),tr(mul(U,T)));
 }
}
// Peierls component deletion including compatibilities and mixed classes. Toy hard
// conflicts matter for original and twisted sums; the numerator must inject into
// nonempty deleted families times exact neutral backgrounds, never into independent plaquettes.
for(let trial=1;trial<=24;trial++){
 const M=9,C=[0,0,1,0,2,0,3,1,2], W=Array.from({length:M},(_,i)=>BigInt(1+(trial+i*3)%7)), L=10n;
 let Z=[0n,0n,0n,0n], R=0n, D=0;
 const nontrivMask=C.reduce((z,c,i)=>c?z|(1<<i):z,0), nNon=bits(nontrivMask);
 for(let f=1;f<1<<M;f++)if(!(f&~nontrivMask)){
  let p=L**BigInt(nNon-bits(f));for(let i=0;i<M;i++)if((f>>i)&1)p*=W[i];R+=p;
 }
 for(let f=0;f<1<<M;f++){
  let allowed=true;
  for(let i=0;i<M;i++)if((f>>i)&1)for(let j=i+1;j<M;j++)if(((f>>j)&1)&&(i+j+trial)%7===0)allowed=false;
  if(!allowed)continue;
  let cls=0,p=L**BigInt(M-bits(f));
  for(let i=0;i<M;i++)if((f>>i)&1){cls^=C[i];p*=W[i];}
  Z[cls]+=p;
  if(cls){
   const rem=f&~nontrivMask, del=f&nontrivMask;
   ok(del!==0);eq(rem|del,f);eq(rem&del,0);
   let subcls=0;for(let i=0;i<M;i++)if((rem>>i)&1)subcls^=C[i];eq(subcls,0);D++;
  }
 }
 ok(D>0);for(let c=1;c<4;c++)ok(Z[c]*L**BigInt(nNon)<=Z[0]*R);
}
console.log(checks+' exact native arbitrary-twist / spin-seam / component-deletion checks');
