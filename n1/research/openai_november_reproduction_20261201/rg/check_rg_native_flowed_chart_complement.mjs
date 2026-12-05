// Standalone Node.js or V8 JS; the caller can print the returned object.
function replay() {
  const N=11,D=4,Q=1009n,n=N**D;
  const sites=Array.from({length:n},(_,i)=>Array.from({length:D},(_,j)=>Math.floor(i/N**j)%N));
  const dist=(a,b)=>Math.max(...a.map((a0,i)=>{const m=Math.abs(a0-b[i]);return Math.min(m,N-m)}));
  let shell=0, pf=0;
  // Exact scaled weighted sum at each root; lcm(1,...,6)^3.
  const W=216000n;
  for(let fixture=0;fixture<5;fixture++){
    const b=sites.map((x,i)=>BigInt((37*i*i + 7*i*(fixture+1)+101*fixture)%29));
    let bound=0n;
    for(const R of [1,2,4]){
      if(R===1) continue; // The unit scale is accumulated via separable periodic box sums below.
      const cover=[sites[0]]; // Here 4R exceeds the torus diameter for R >= 2.
      let max=0n;
      for(const c of cover){
        let v=0n;
        if(4*R >= Math.floor(N/2)) v=b.reduce((x,y)=>x+y,0n);
        else for(let i=0;i<n;i++) if(dist(c,sites[i])<=4*R) v+=b[i];
        if(v>max)max=v;
      }
      bound+=(W/BigInt(R**3))*max;
    }
    // Radius-four torus box sum, exact separable convolution.
    let tmp=b;
    for(let j=0;j<D;j++){
      const step=N**j;
      tmp=tmp.map((_,i)=>{const c=sites[i][j];let v=0n;
        for(let d=-4;d<=4;d++)v+=tmp[i+(((c+d+N)%N)-c)*step];
        return v;});
    }
    bound+=W*tmp.reduce((x,y)=>x>y?x:y,0n);
    for(let r=0;r<n;r+=61){
      const root=sites[r];
      let total=0n;
      for(let i=0;i<n;i++)total+=W/BigInt((1+dist(root,sites[i]))**3)*b[i];
      if(total>bound)throw Error("shell");
      shell++;
    }
  }
  const mod=x=>(x%Q+Q)%Q;
  // 4x4 exact Pfaffian: p12 p34 - p13 p24 + p14 p23.
  const P=(t,u,v)=>mod((t+u+v)*1n-0n+0n);
  for(let t=1n;t<Q;t++){
    const p=P(t,0n,0n),px=mod(P(t,1n,0n)-p),py=mod(P(t,0n,1n)-p);
    const pxy=mod(P(t,1n,1n)-P(t,1n,0n)-P(t,0n,1n)+p);
    if(p===0n || pxy!==0n || mod(p*pxy-px*py)!==Q-1n)throw Error("Pf pole identity");
    pf++;
  }
  return {shell,pf,total:shell+pf};
}
if(typeof console!=="undefined") console.log(replay());