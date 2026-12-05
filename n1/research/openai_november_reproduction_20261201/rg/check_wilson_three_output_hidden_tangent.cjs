// Node or hosted V8. Exact finite modular/group checks only.
function check() {
  const p=1009, mod=x=>(x%p+p)%p, inv=x=>{for(let y=1;y<p;y++)if(mod(x*y)===1)return y;throw Error("zero inverse");};
  const qmul=(a,b)=>[
    a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
    a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
    a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
    a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]
  ].map(mod);
  const one=[1,0,0,0], invq=a=>a.map((z,i)=>i?mod(-z):z);
  let geo=0, coeff=0, ap=0;
  for(const N of [6,12]){
    const sites=Array.from({length:N**4},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/N**j)%N));
    const x0=[1,1,0,0], axis=2;
    const hop=(x,j)=>x.map((v,k)=>k===j?(v+1)%N:v);
    for(const num of [1,2,3,4,5,6,7]){
      const u=[mod((1-num*num)*inv(1+num*num)),mod(2*num*inv(1+num*num)),0,0];
      const link=(x,j)=>j===axis&&x.every((v,i)=>x0[i]===v)?u:one;
      for(const x of sites.filter(x=>x.every(v=>v%3===0)))for(let j=0;j<4;j++){
        let z=x,a=one;for(let k=0;k<3;k++){a=qmul(a,link(z,j));z=hop(z,j);}
        if(a.some((y,i)=>y!==one[i]))throw Error("straight block sees internal link");geo++;
      }
      let cnt=0,E=0;
      for(const x of sites)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
        const w=qmul(qmul(qmul(link(x,i),link(hop(x,i),j)),invq(link(hop(x,j),i))),invq(link(x,j)));
        if(w.some((y,k)=>y!==one[k])){
          if(w[0]!==u[0])throw Error("plaquette score");cnt++;
        }
        E=mod(E+w[0]-1);
      }
      if(cnt!==6||E!==mod(6*(u[0]-1)))throw Error("six plaquettes");geo++;
    }
  }
  for(let N=6;N<=600;N+=6)for(let t=0;t<N;t++){
    if((2*t+1)%N===0)throw Error("AP sine zero");ap++;
  }
  const pf6=A=>{
    if(A.length===0)return 1;let z=0;
    for(let j=1;j<A.length;j++) {
      const ix=A.map((_,i)=>i).filter(i=>i!==0&&i!==j);
      z=mod(z+(j%2?1:-1)*A[0][j]*pf6(ix.map(i=>ix.map(k=>A[i][k]))));
    }return z;
  };
  for(let n=1;n<=50;n++){
    const mat=(k,rs)=>Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>i===j?0:mod((i<j?1:-1)*rs(Math.min(i,j),Math.max(i,j)))));
    const a=mat(6,(i,j)=>((i+5)*(j+2)*n**2+j*n+i)%p),d=mat(6,(i,j)=>((i+1)*(j+7)*(n+6)+j*j)%p);
    const f=t=>pf6(a.map((r,i)=>r.map((z,j)=>mod(z+t*d[i][j]))));
    const grad=mod((8*(f(1)-f(-1))-(f(2)-f(-2)))*inv(12));
    let ex=0;
    for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
      const ix=[0,1,2,3,4,5].filter(k=>k!==i&&k!==j);ex=mod(ex+(-1)**(i+j+1)*d[i][j]*pf6(ix.map(r=>ix.map(s=>a[r][s]))));
    }
    if(grad!==ex)throw Error("Pfaffian cofactor derivative");coeff++;
  }
  return {geo,ap,coeff,total:geo+ap+coeff};
}
if(typeof console!=="undefined") console.log(check());

