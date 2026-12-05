```js
// Standalone exact marked-walk support replay (node). No floating point.
// This graph polynomial checks the itinerary argument, not a gauge sign.
function ok(b,msg){if(!b)throw Error(msg);}
function fixture(N,edgeMasks,origin,target,outside=-1){
  const M=edgeMasks.reduce((a,b)=>a|b,0), D=1<<M.toString(2).length;
  const U=D-1,L=Array.from({length:N},()=>Array(D).fill(Infinity));
  L[origin][0]=0;
  for(let d=0;d<N*D;d++)for(let a=0;a<N;a++)for(let u=0;u<D;u++)if(L[a][u]===d){
    for(const [b,e] of [[(a+1)%N,a],[(a+N-1)%N,(a+N-1)%N]]){
      let v=u|edgeMasks[e]; if(L[b][v]>d+1)L[b][v]=d+1;
    }
  }
  const shortest=L[target][M],rmax=10;
  function counts(outsideWeight){
    let a=Array.from({length:N},()=>Array(D).fill(0n));a[origin][0]=1n;
    const h=[];
    for(let d=0;d<=2*rmax+1;d++){
      h[d]=a[target][M];
      const z=Array.from({length:N},()=>Array(D).fill(0n));
      for(let x=0;x<N;x++)for(let u=0;u<D;u++)if(a[x][u]){
        z[x][u]+=a[x][u]; // Wilson onsite part.
        for(const [y,e] of [[(x+1)%N,x],[(x+N-1)%N,(x+N-1)%N]]){
          const m=edgeMasks[e],w=e===outside?BigInt(outsideWeight):1n;
          // Source coefficient from product of nilpotent (1+z_j) factors.
          for(let v=m;;v=(v-1)&m){if(!(u&v))z[y][u|v]+=w*a[x][u];if(v===0)break;}
        }
      }
      a=z;
    }
    return h;
  }
  const h=counts(1);
  for(let n=0;n<=rmax;n++){
    let choose=1n,v=0n;
    for(let j=0;j<=n;j++){
      v+=(j%2?-1n:1n)*choose*h[2*j+1]; // H(1-H²)^n, coefficient only.
      if(j<n)choose=choose*BigInt(n-j)/BigInt(j+1);
    }
    if(2*n+1<shortest)ok(v===0n,"marked coefficient appeared before required itinerary");
  }
  ok(h[shortest]>0n,"missing first feasible path");
  if(outside>=0){
    const k=counts(2);
    // Re-run with an extra mask at the changed link; presence is mandatory.
    const edges=edgeMasks.slice();edges[outside]|=D;
    let I=Array.from({length:N},()=>Array(2*D).fill(Infinity));I[origin][0]=0;
    for(let d=0;d<N*2*D;d++)for(let a=0;a<N;a++)for(let u=0;u<2*D;u++)if(I[a][u]===d)
      for(const [b,e] of [[(a+1)%N,a],[(a+N-1)%N,(a+N-1)%N]]){
        let v=u|edges[e];if(I[b][v]>d+1)I[b][v]=d+1;
      }
    const exit=I[target][M|D];for(let d=0;d<exit;d++)ok(h[d]===k[d],"premature changed exterior effect");
    ok(k[exit]>h[exit],"missing first exterior effect");
  }
  return shortest;
}
let tested=0;
for(let N=6;N<=10;N++)for(let end=0;end<3;end++){
  const tags=Array(N).fill(0);tags[0]=1;tags[1]=2;tags[2]=4;
  fixture(N,tags,0,end,N-2);tested++;
  tags[0]=3;tags[1]=0;tags[2]=4; // repeated polar labels on one actual edge.
  fixture(N,tags,0,end,N-2);tested++;
}
let f=1n;for(let k=1;k<=32;k++){f*=BigInt(k);ok(BigInt(k)**BigInt(k)<=3n**BigInt(k)*f,"Cauchy multiplicity allocation");}
console.log("exact marked-route, repeated-edge, exterior-exit and local factorial controls",tested);
```
This is a lattice graph and exact nilpotent hopping-polynomial support verifier, not a physical sign or source-normalization certificate.
