// Exact finite checks for C12 analytic bounds, not a physical ensemble replay.
let checks=0;
function ck(c,name){checks++;if(!c)throw Error(name)}
const N=6,V=N**4, ids=k=>Array.from({length:k},(_,i)=>i), D=ids(4), xs=n=>D.map(j=>(n/N**j|0)%N), id=x=>x.reduce((a,b,j)=>a+b*N**j,0);
const tr=(n,j,k=1)=>id(xs(n).map((x,i)=>i===j?(x+k+N)%N:x));
const plt=(n,i,j)=>[4*n+i,4*tr(n,i)+j,4*tr(n,j)+i,4*n+j];
const coarsePath=new Set;
const root=ids(V).filter(n=>xs(n).every(x=>x%3===0));
for(const n of root)for(const i of D)for(const k of [0,1,2])coarsePath.add(4*tr(n,i,k)+i);
for(const [i,j] of D.flatMap(i=>D.filter(j=>j>i).map(j=>[i,j]))){
 const x=id(D.map(k=>k===j?0:k!==i?1:0));ck(!coarsePath.has(4*x+i),'release truly private');
 const layer=n=>xs(n)[j]===1?1:xs(n)[j]===N-1?-1:0;
 let touch=0;
 for(const n of ids(V))for(const i0 of D)for(const j0 of D.filter(j0=>j0>i0)){
  const es=plt(n,i0,j0), angle=es.reduce((t,e,l)=>t+(e%4===i?(l<2?1:-1)*layer(e/4|0):0),0);
  ck(Math.abs(angle)<=1,'strictly feasible parallel-layer field');
  if(es.includes(4*x+i)&&angle){touch++;ck(i0===i&&j0===j,'only opposed staples carry field');}
 }
 ck(touch===2,'two opposite constraints');
}
// Exact one-link logarithmic price constants and Gaussian-exponent completion.
ck(2n*6n**2n<9n**2n,'6 sqrt(2)+24 <33');
for(let a=1n;a<=16n;a++)for(let K=1n;K<=32n;K++)for(let u=0n;u<=32n;u++){
 const d=16n;ck(a*a*u*u+4n*K*K*d*d-4n*a*K*u*d>=0n,'Young Gaussian bound');
}
// Rational angular collar model: q, c± on opposite sides of origin in
// three-dimensional quaternion sections. Verify the support inequality.
function cp(t,d){return [d*d-t*t,2n*t*d,d*d+t*t]}
for(let c=1n;c<=16n;c++)for(let t=0n;t<c;t++)for(let v=-20n;v<=20n;v++){
 const [CR,,DR]=cp(c,480n),[C,S,A]=cp(t,480n),[z,w,B]=cp(v,500n);
 if((z*C+w*S)*DR>CR*A*B && (z*C-w*S)*DR>CR*A*B)ck(z*C*DR>CR*A*B,'pinched collar algebra');
}
// Pushforward Markov for exact integer lifted weights on 64 finite fibers.
for(let seed=0;seed<80;seed++){
 const w=ids(64).map(i=>1+((17*i*i+31*seed+11*i*seed)%157)), f=ids(64).map(i=>(i^seed)%7);
 const inG=ids(64).map(i=>(i*i+seed)%11===0), Z=w.reduce((a,b)=>a+b,0), G=w.reduce((a,b,i)=>a+(inG[i]?b:0),0);
 for(let r=1;r<=12;r++){
  let bad=0;for(let t=0;t<7;t++){
   let a=0,b=0;for(let i=0;i<64;i++)if(f[i]===t){a+=w[i];if(inG[i])b+=w[i]}
   if(12*b>r*a)bad+=a;
  }
  ck(r*bad<=12*G,'unnormalized conditional Markov comparison');
 }
}
// Haar rarity coefficient: 3 dimensions per exclusive link and >=V/6.
// Whole-volume lower is product of four 3-dimensional beta^-1/2 caps per site.
ck(3*Math.ceil(V/6)>=V/2,'Haar fine rarity leading exponent');
ck(4*3===2*6,'full denominator beta exponent');
console.log({checks,scope:'exact geometry, arithmetic, conditional pushforward; no physical tail sampled'});

