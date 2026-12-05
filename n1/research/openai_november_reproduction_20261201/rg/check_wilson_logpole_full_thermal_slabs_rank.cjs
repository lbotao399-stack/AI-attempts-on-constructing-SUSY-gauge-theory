// Node/V8. Integer exact finite inputs for the thermal-slab proof.
function run(){
 function check(b,m){if(!b)throw Error(m);}
 let anchors=0,energy=0,weights=0,hessian=0,div=0;
 function geometry(N){
  const sites=Array.from({length:N**4},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/N**j)%N));
  const hop=(x,j)=>x.map((v,k)=>k===j?(v+1)%N:v);
  const key=(x,j)=>j+4*x.reduce((s,v,k)=>s+v*N**k,0);
  const links=new Map();
  for(const x of sites)if(x[3]%3===0)for(let j=0;j<3;j++)links.set(key(x,j),0);
  const plaques=[];
  for(const x of sites)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   const e=[[key(x,i),1],[key(hop(x,i),j),1],[key(hop(x,j),i),-1],[key(x,j),-1]].filter(([k])=>links.has(k));
   if(j===3 && e.length){check(e.length===1,"two active links share temporal plaquette");links.set(e[0][0],links.get(e[0][0])+1);anchors++;}
   if(j<3&&e.length)plaques.push(e);
  }
  for(const v of links.values()){check(v===2,"two frozen-neighbor anchors");anchors++;}
  for(let f=0;f<17;f++){
   const vec=k=>((k*k+f*(k+1))%29)-14;
   const d=plaques.map(e=>e.reduce((s,[k,t])=>s+t*vec(k),0));
   const adj=new Map(Array.from(links.keys(),k=>[k,2*vec(k)]));
   plaques.forEach((e,i)=>e.forEach(([k,t])=>adj.set(k,adj.get(k)+t*d[i])));
   let lhs=0,base=0;
   for(const [k,v] of adj){lhs+=vec(k)*v;base+=vec(k)**2;}
   check(lhs===2*base+d.reduce((s,x)=>s+x*x,0),"positive gauge Hessian form");energy++;
  }
 }
 for(const n of [6,12])geometry(n);
 for(let n=3;n<45;n++){
  const w=Array.from({length:n},(_,i)=>BigInt(i*i%41)-20n);
  const abs=x=>x<0n?-x:x, dist=(i,j)=>Math.min(Math.abs(i-j),n-Math.abs(i-j));
  const B=Array.from({length:n},(_,i)=>w.map((x,j)=>x*(1n<<BigInt(n-dist(i,j)))));
  let s=0n;
  for(const r of B){
   const a=r.reduce((q,t)=>q+t*t,0n),b=r.reduce((q,t)=>q+abs(t),0n);
   check(a<=b*b,"weighted vector inequality");weights++;s+=b;
  }
  const col=Array.from({length:n},(_,j)=>1n<<BigInt(n-dist(0,j))).reduce((a,b)=>a+b,0n);
  check(s===col*w.reduce((a,b)=>a+abs(b),0n),"root column sum");weights++;
 }
 for(let n=3;n<=30;n++)for(let root=0;root<n;root++){
  const G=(i,j)=>BigInt((i*37 + j*67 + i*j)%13)-6n;
  let xy=0n,xx=0n,yy=0n;
  for(let f=0;f<n;f++){
   const x=G(root,f),y=G(f,root);xy+=(x<0n?-x:x)*(y<0n?-y:y);xx+=x*x;yy+=y*y;
  }
  check(xy*xy<=xx*yy,"trace Hessian row Cauchy");hessian++;
 }
 // 1D compact support polynomial analogue: rho=(A−x^2), v=x(1−x^2), xscore=−x^2.
 // Integral scaled by 315 to represent every even monomial moment through degree eight.
 const I=p=>p.reduce((s,x,i)=>s+(i%2?0:630*x/(i+1)),0);
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c;};
 const drv=a=>a.slice(1).map((x,i)=>x*(i+1));
 for(let A=2;A<=72;A++){
  const rv=mul([A,0,-1],[0,1,0,-1]),q=[0,0,-1];
  check(I(drv(rv))===0,"compact divergence mean");
  check(I(mul(q,drv(rv)))===-I(mul(drv(q),rv)),"divergence covariance");
  div+=2;
 }
 return {anchors,energy,weights,hessian,div,total:anchors+energy+weights+hessian+div};
}
if(typeof console!=="undefined")console.log(run());
