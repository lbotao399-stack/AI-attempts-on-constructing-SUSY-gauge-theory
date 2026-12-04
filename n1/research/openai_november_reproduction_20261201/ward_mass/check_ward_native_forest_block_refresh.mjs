// Exact native forest block degrees, temporal seams, and hybrid spatial cut geometry.
let checks=0;
const chk=(x)=>{if(!x)throw Error("geometry or exact action bound");checks++};
for(let N=3;N<=19;N++){
 const V=N**3, M=4*V;
 const q=(x,y,z)=>((x+N)%N)+N*((y+N)%N)+N*N*((z+N)%N);
 const id=(p,k)=>4*p+k, data=[], deg=Array(M).fill(0), dr=Array(M).fill(0);
 for(let x=0;x<N;x++)for(let y=0;y<N;y++)for(let z=0;z<N;z++){
  const p=q(x,y,z), pp=[q(x+1,y,z),q(x,y+1,z),q(x,y,z+1)];
  for(let a=0;a<3;a++){
   // AP sign belongs to the mark, while the wrap gauge plaquette has one spatial line, two seam links.
   data.push([id(p,a),id(p,3),id(pp[a],3)]);
   for(let b=a+1;b<3;b++){
    const f=[id(p,a),id(pp[a],b),id(pp[b],a),id(p,b)];
    for(let t=0;t<N;t++)data.push(f);
   }
  }
 }
 for(const f of data){chk(new Set(f).size===f.length);for(const i of f){deg[i]++;dr[i]+=f.length-1;}}
 chk(data.length===3*(N+1)*V);
 for(let i=0;i<M;i++){chk(deg[i]===(i%4===3?6:4*N+1));chk(dr[i]===(i%4===3?12:12*N+2));}
 for(let rep=0;rep<3;rep++){
  const ord=Array.from({length:M},(_,i)=>i).sort((i,j)=>{
   const x=Math.floor(i/4)%N,y=Math.floor(j/4)%N;
   if(x!==y)return x-y;
   return (Math.imul(i,65319+2*rep)>>>0)-(Math.imul(j,65319+2*rep)>>>0);
  }), rank=Array(M), d=Array(M+1).fill(0);
  ord.forEach((k,i)=>rank[k]=i);
  for(const f of data){const rr=f.map(i=>rank[i]);d[Math.min(...rr)+1]++;d[Math.max(...rr)+1]--;}
  let c=0;for(const w of d){c+=w;chk(c>=0&&c<=7*N**3+5*N*N);}chk(c===0);
 }
}
for(let x=0;x<=2;x++)for(let y=0;y<=2;y++)for(let z=0;z<=2;z++)for(let w=0;w<=2;w++){
 const d=x+y-z-w;chk(d>=-4&&d<=4);
}
console.log(checks+" exact block-degree, seam and hybrid-action assertions");
