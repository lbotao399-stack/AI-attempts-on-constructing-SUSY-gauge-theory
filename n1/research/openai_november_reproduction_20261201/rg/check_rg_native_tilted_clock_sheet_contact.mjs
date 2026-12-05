import assert from 'node:assert/strict';
const P=65537,md=x=>((x%P)+P)%P,half=(P+1)/2;
function pow(a,n){let out=1;for(;n;n=Math.floor(n/2),a=md(a*a))if(n%2)out=md(out*a);return out;}
const inv=a=>{assert.notEqual(md(a),0);return pow(md(a),P-2)};
const I=pow(3,16384),inv2i=inv(2*I);
let checks=0,fixtures=0,skipped=0;
const eq=(a,b)=>{assert.equal(md(a),md(b));checks++};
const dot=(a,b)=>a.reduce((z,q,i)=>z+q*b[i],0);
for(const N of [4,8,16]){
 const RR=pow(3,(P-1)/(2*N)),rj=Array.from({length:2*N},(_,i)=>pow(RR,i)),r=j=>rj[((j%(2*N))+2*N)%(2*N)];
 eq(r(N),-1);
 const C=Array.from({length:2*N},(_,j)=>md((r(j)+r(-j))*half)),S=Array.from({length:2*N},(_,j)=>md((r(j)-r(-j))*inv2i));
 const w=j=>((j%(2*N))+2*N)%(2*N);
 const grid=[];for(let x=0;x<N;x++)for(let y=0;y<N;y++)for(let z=0;z<N;z++)grid.push([2*x,2*y,2*z]);
 const key=k=>k.reduce((a,b)=>N*a+w(b)/2,0);
 const ps=Array.from({length:N},(_,i)=>2*i+1), clocks=[[-2,1],[1,-1],[0,0]];
 for(const mass of [0,1,-1]){
  const G=ps.map(p=>grid.map(k=>{
   const k4=[p,...k],a=md(mass*inv(N)+k4.reduce((s,j)=>s+1-C[j],0)),ss=k4.map(j=>S[j]),den=md(a*a+dot(ss,ss));
   return den===0?null:[a,...ss].map(v=>md(v*inv(den)));
  }));
  if(G.some(row=>row.includes(null))){skipped++;continue;}
  const vector=[[0,0,0],[1,0,0],[1,-1,2],[-2,3,1],[2,0,0]];
  for(const a of vector)for(const [b,bb] of clocks){
   const M=grid.map(base=>{
    const q=base.map((j,h)=>w(j+a[h])),v=[0,0,0,0,0];
    for(let pi=0;pi<N;pi++){
      const p=ps[pi],k=q.map((j,h)=>w(j-a[h]*p)); 
      eq(q[0],w(k[0]+a[0]*p));eq(q[1],w(k[1]+a[1]*p));eq(q[2],w(k[2]+a[2]*p));
      const v0=G[pi][key(k)],f=r(p*(b-bb));
      for(let j=0;j<v.length;j++)v[j]=md(v[j]+v0[j]*f);
    }
    return [q,v];
   });
   for(const [x,y] of [[[0,0,0],[0,0,0]],[[N-1,1,2],[0,N-1,N-2]],[[2,3,1],[N-1,N-2,3]]]){
    const raw=Array(5).fill(0),mult=Array(5).fill(0),z=x.map((q,i)=>q-y[i]);
    const t=dot(a,x)+b,s=dot(a,y)+bb,tf=t-N*Math.floor(t/N),sf=s-N*Math.floor(s/N),seam=(Math.floor(t/N)-Math.floor(s/N))%2?-1:1;
    for(let pi=0;pi<N;pi++)for(let i=0;i<grid.length;i++){
     const c=r(ps[pi]*(tf-sf)+dot(grid[i],z))*seam;
     for(let j=0;j<5;j++)raw[j]=md(raw[j]+c*G[pi][i][j]);
    }
    for(const [q,v] of M){const c=r(dot(q,z));for(let j=0;j<5;j++)mult[j]=md(mult[j]+c*v[j]);}
    for(let j=0;j<5;j++)eq(raw[j],mult[j]);fixtures++;
   }
  }
 }
}
console.log({checks,fixtures,skipped});
