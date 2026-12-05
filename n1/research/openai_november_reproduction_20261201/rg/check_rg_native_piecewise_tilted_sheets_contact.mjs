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
 const ps=Array.from({length:N},(_,i)=>2*i+1), clocks=[[-2,1],[1,-1],[0,0],[-5*N-3,4*N+1],[N/2,3*N+N/4]];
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


let geometry=0, phases=0;
const yes=b=>{assert.ok(b);geometry++;};
for(const N of [6,12,20,30]){
 const cy=q=>{const a=((q%N)+N)%N;return Math.min(a,N-a);};
 const xvec=Array.from({length:N},(_,i)=>i);
 const Ys=xvec.flatMap(a=>xvec.flatMap(b=>xvec.map(c=>[a,b,c])));
 const starts=[[0,0,0],[N-1,0,2],[1,N-2,3],[N/2,N/2,N/2],[4%N,5%N,7%N]];
 const W=h=>1<<(7-Math.floor(Math.log2(1+h)/2));
 const V=d=>1<<(18-3*Math.floor(Math.log2(1+d)));
 for(const [a,b] of [[[0,0,0],[1,0,0]],[[1,-1,2],[-2,3,1]],[[4,0,1],[0,0,1]]])for(const [i,j] of [[0,0],[N+N/2,-N-3],[2,N-1]])for(const reverse of [false,true]){
  const aa=reverse?b:a,bb=reverse?a:b,du=reverse?j:i,dv=reverse?i:j;
  const w=aa.map((q,k)=>q-bb[k]);
  const C=1+Math.max(...aa.map(Math.abs),...bb.map(Math.abs));
  const hj=y=>cy(dot(w,y)+du-dv);
  for(const x of starts){
   const h=hj(x),g=Array.from({length:N},()=>Array(N).fill(0));let Schur=0;
   for(const y of Ys){
    const ds=x.reduce((s,v,k)=>s+cy(v-y[k]),0), dist=ds+cy(dot(aa,x)+du-dot(bb,y)-dv),hy=hj(y);
    yes(h<=C*dist&&hy<=C*dist);
    Schur+=W(hy)*V(dist);
    g[Math.max(...x.map((v,k)=>cy(v-y[k])))][hy]++;
   }
   yes(Schur<=4096*(1<<18)*W(h));
   for(let r=0;r<=N/2;r++)for(let s=0;s<=N/2;s++){
    g[r][s]+=(r?g[r-1][s]:0)+(s?g[r][s-1]:0)-(r&&s?g[r-1][s-1]:0);
    yes(g[r][s] <= (2*r+1)**2*(2*s+1)*(1+Math.max(...w.map(Math.abs))));
   }
  }
 }
}
for(const N of [8,16,32]){
 const root=pow(3,(P-1)/(16*N)), wi=t=>pow(root,((t%(16*N))+16*N)%(16*N));
 for(let shift=0;shift<8;shift++)for(let j=0;j<N;j++)for(let d=0;d<2*N;d++){
  // In units Delta/8: phases at (j+theta)Delta and -(j+1-theta)Delta.
  // wi has one extra factor of 2 in the finer angular grid.
  const u=2*(8*j+shift),v=-2*(8*(j+1)-shift),s=2*(8*j+4),h=2*(shift-4);
  eq(wi(u*d)-wi(v*d),wi(h*d)*(wi(s*d)-wi(-s*d)));phases++;
 }
}
console.log({wilsonAndPhaseComparisons:checks,phasePairs:phases,wilsonFixtures:fixtures,skipped,geometry});
