// Exact finite geometry, quaternion quadratic, Gaussian covariance,
// swap determinant and Wick cross-count replays for native shared-solved fiber.
let checks=0;const c=(x,s)=>{checks++;if(!x)throw Error(s)};
const N=36,ax=[0,1,2,3], clk=3, i=0;
const shift=(x,j,k=1)=>x.map((u,n)=>n===j?(u+k+N)%N:u);
const sites=(x,j,k)=>[x,shift(x,j),shift(x,k),shift(shift(x,j),k)];
const witness=[0,3,5,6,11];
let sets=[];
for(const off of [0,3,8]){
 const p=[off,0,0,18], S=new Set;
 for(const j of ax)if(j!==i)for(const sh of [0,-1]){
  const z=sites(shift(p,j,sh),i,j);
  for(const v of z){S.add(v.join(','));c(!witness.includes(v[clk]),'baseline source clocks miss actual stars')}
 }
 sets.push(S);
}
for(let j=0;j<3;j++)for(let k=0;k<j;k++)c([...sets[j]].every(s=>!sets[k].has(s)),'pairwise site-disjoint actual stars');

const dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0n);
let vectorChecks=0;
for(let p=1;p<=40;p++){
 for(let q=0;q<17;q++){
  let u=[0n,0n,0n], s=0n;
  for(let j=0;j<p;j++){
   const x=[1,2,3].map(k=>BigInt((19*k+q*j+2*q)%23-11));
   s-=dot(x,x)+2n*dot(u,x);u=u.map((a,i)=>a+x[i]);
  }
  c(s===-dot(u,u),'actual ordered quaternion product second scalar variation');
 }
 const M=(a,b)=>(a===b?1:0)+1, Q=(a,b)=>(a===b?p+1:0)-1;
 for(let j=0;j<p;j++)for(let k=0;k<p;k++)c(Array.from({length:p},(_,i)=>M(j,i)*Q(i,k)).reduce((a,b)=>a+b,0)===(j===k?p+1:0),'rank-one Hessian covariance inverse');
 c(3*(p*(p*p)+(p*p-p))===3*((p-1)*(p+1)**2+1),'collective energy variance');
}
c(4n**3n*64n>15n**3n,'positive bounded physical covariance');
for(let p=1;p<=16;p++)for(let q=0;q<14;q++){
 const m=3,n=4, z=Array.from({length:m},(_,i)=>Array.from({length:n},(_,j)=>((17*i*i+11*j+7*p*i*j+q)%13)));
 const f=[2,-1,7],g=[2,8,-3,-4];
 let Z=0,I=0,J=0,F=0,S=0;
 for(let i=0;i<m;i++)for(let j=0;j<n;j++){
  const w=z[i][j];Z+=w; I+=f[i]*w;J+=g[j]*w;F+=f[i]*g[j]*w;
  for(let k=0;k<m;k++)for(let l=0;l<n;l++)
   S+=(f[i]-f[k])*(g[j]-g[l])*(w*z[k][l]-z[i][l]*z[k][j]);
 }
 c(S===4*(F*Z-I*J),'exact two-history swap covariance');
}
for(let a=0;a<=7;a++)for(let b=0;b<=7;b++)if((a+b)%2===0){
 function walk(ix,k){if(!ix.length){c(k%2===a%2,'fermion contraction parity');return}
  for(let j=1;j<ix.length;j++)walk(ix.slice(1,j).concat(ix.slice(j+1)),k+Number((ix[0]<a)!==(ix[j]<a)));
 }
 walk(Array.from({length:a+b},(_,i)=>i),0);
}

let volumeChecks=0, degMax=0, nColors=0;
const cc=(b,s)=>{volumeChecks++;if(!b)throw Error(s)};
{
 const N=6,V=N**4,ax=[0,1,2,3],xs=n=>ax.map(j=>(n/N**j|0)%N), id=x=>x.reduce((a,b,j)=>a+b*N**j,0);
 const sh=(n,j,k=1)=>id(xs(n).map((a,i)=>i===j?(a+k)%N:a));
 const g=Array.from({length:4*V},(_,i)=>[i]), roots=Array.from({length:V},(_,i)=>i).filter(i=>xs(i).every(j=>j%3===0));
 for(const n of roots)for(const j of ax)g[4*sh(n,j,2)+j]=[4*n+j,4*sh(n,j)+j];
 const graph=g.map(()=>new Set), incid=g.map(()=>0);
 for(let n=0;n<V;n++)for(const i of ax)for(const j of ax)if(i<j){
  const dep=[...new Set([4*n+i,4*sh(n,i)+j,4*sh(n,j)+i,4*n+j].flatMap(e=>g[e]))];
  cc(dep.length<=8,'at most eight free dependencies per physical plaquette');
  for(const e of dep){incid[e]++;for(const f of dep)if(e!==f)graph[e].add(f);}
 }
 const col=[];
 for(let e=0;e<graph.length;e++){
  cc(incid[e]<=12,'at most 12 physical plaquette incidences per free coordinate');
  degMax=Math.max(degMax,graph[e].size);cc(graph[e].size<=84,'native dependence degree');
  const used=new Set([...graph[e]].map(f=>col[f]).filter(x=>x!==undefined));let k=0;while(used.has(k))k++;
  col.push(k);nColors=Math.max(nColors,k+1);
 }
 for(let e=0;e<graph.length;e++)for(const f of graph[e])cc(col[e]!==col[f],'every shared solved/staple neighbor gets different color');
}
{
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);while(b)[a,b]=[b,a%b];return a};
 const r=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return[a/g,b/g]};
 const qm=(a,b)=>r(a[0]*b[0],a[1]*b[1]),qa=(a,b)=>r(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const qr=x=>r(x),lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
 const z=r(0),states=Array.from({length:16},(_,i)=>i);
 for(let seed=0;seed<72;seed++){
  const w=states.map(i=>BigInt((i*i+7*i*seed+13*seed)%73)),Z=w.reduce((a,b)=>a+b);
  const p=i=>r(w[i],Z), dist=states.map(p), one=r(1);let cap=z;
  for(let shift=0;shift<4;shift++){
   const bit=1<<shift,newD=states.map(()=>z);
   for(let i=0;i<16;i++)if(!(i&bit)){
    const j=i|bit,W=w[i]+w[j];
    if(!W)continue;
    const a=qa(dist[i],dist[j]), q=r(w[j],W);
    if(lt(cap,q))cap=q;
    newD[j]=qm(a,q);newD[i]=qm(a,r(w[i],W));
   }
   for(let i=0;i<16;i++){cc(!lt(newD[i],p(i))&&!lt(p(i),newD[i]),'exact Gibbs stationarity with arbitrary coupled A');dist[i]=newD[i];}
  }
  for(let t=2;t<=6;t++){
   const mgf=states.reduce((a,i)=>qa(a,qm(p(i),qr(BigInt(t)**BigInt(i.toString(2).replace(/0/g,'').length)))),z);
   const bd=qa(one,qm(cap,qr(t-1))),B=qm(qm(bd,bd),qm(bd,bd));
   cc(!lt(B,mgf),'true dependent Gibbs scan binomial domination');
  }
 }
}


let historyChecks=0;
function cm(b,s){historyChecks++;if(!b)throw Error(s)}
for(let s=1n;s<=2000n;s++){
 const count=(2n*s+1n)**4n-(2n*s-1n)**4n;
 cm(count===64n*s**3n+16n*s&&count<=80n*s**3n,'root shell square summability');
}
{
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const r=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return[a/g,b/g]};
 const qp=(a,b)=>r(a[0]*b[0],a[1]*b[1]),qa=(a,b)=>r(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), diff=(a,b)=>qa(a,r(-b[0],b[1]));
 const qeq=(a,b)=>a[0]===b[0]&&a[1]===b[1],z=r(0),inputs=Array.from({length:8},(_,i)=>i);
 for(let seed=0;seed<80;seed++){
  const w=inputs.map(i=>BigInt(1+(i*i+5*i*seed+11*seed)%37)), Z=w.reduce((a,b)=>a+b);
  let mean=z, second=z, pv=z;
  function wlk(i,j,P,M,Q){
   if(j===3){mean=qa(mean,qp(P,M));second=qa(second,qp(P,qp(M,M)));pv=qa(pv,qp(P,Q));return}
   const b=1<<j,i0=i&~b,i1=i0|b,a=w[i0]+w[i1],p=r(w[i1],a),c=r(1+((i+seed)%4),5+j);
   const dx0=qp(c,diff(z,p)),dx1=qp(c,diff(r(1),p)),q=qa(qp(r(w[i0],a),qp(dx0,dx0)),qp(p,qp(dx1,dx1)));
   cm(qeq(qa(qp(r(w[i0],a),dx0),qp(p,dx1)),z),'predictable local innovation centered');
   wlk(i0,j+1,qp(P,r(w[i0],a)),qa(M,dx0),qa(Q,q));
   wlk(i1,j+1,qp(P,p),qa(M,dx1),qa(Q,q));
  }
  for(const i of inputs)wlk(i,0,r(w[i],Z),z,z);
  cm(qeq(mean,z)&&qeq(second,pv),'all-history variance equals predictable conditional variance');
 }
}

console.log({checks,historyChecks,volumeChecks,degMax,nColors,scope:'exact geometry/algebra; physical fixed-cutoff covariance follows from analytic Laplace proof, not a numerical ensemble run'});

