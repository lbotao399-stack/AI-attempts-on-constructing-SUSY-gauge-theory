// Finite periodic support/all-owner test, 2D square analogue of actual pad/parts.
let checks=0;
for(const N of [5,7,13,23]) for(let trial=0;trial<64;trial++){
 const S=N*N,B=1,idx=(x,y)=>((x%N+N)%N)*N+(y%N+N)%N;
 const dist=(a,b)=>Math.max(Math.min(Math.abs(Math.floor(a/N)-Math.floor(b/N)),N-Math.abs(Math.floor(a/N)-Math.floor(b/N))),Math.min(Math.abs(a%N-b%N),N-Math.abs(a%N-b%N)));
 const faces=Array.from({length:S},(_,z)=>[z,idx(Math.floor(z/N)+1,z%N),idx(Math.floor(z/N)+1,z%N+1),idx(Math.floor(z/N),z%N+1)]);
 let flags=new Set();for(let i=0;i<S;i++){if(((i*7477+trial*7919)%1009)<(1+trial%11)*3)for(let x of faces[i])flags.add(x)}
 const touch=(a,b)=>Array.from({length:S},(_,i)=>i).some(x=>dist(x,a)<=2*B&&dist(x,b)<=2*B);
 let un=new Set(flags),comps=[];
 while(un.size){let a=un.values().next().value,C=new Set([a]);un.delete(a);for(let b of C)for(let t of un)if(touch(b,t)){un.delete(t);C.add(t)}comps.push(C);}
 const extent=comps.map(C=>new Set(Array.from({length:S},(_,i)=>i).filter(i=>[...C].some(x=>dist(i,x)<=2*B))));
 for(let i=0;i<extent.length;i++)for(let j=0;j<i;j++)if([...extent[i]].some(x=>extent[j].has(x)))throw Error("overlap");
 for(let i=0;i<extent.length;i++){let X=extent[i],D=comps[i];if([...X].filter(x=>flags.has(x)).length!==D.size)throw Error("clamp");}
 for(let f of faces){let marks=comps.filter(C=>f.some(x=>C.has(x)));let healthy=!f.some(x=>flags.has(x));if((healthy?1:0)+marks.length!==1)throw Error("cutoff ownership");if(marks.length){let k=comps.indexOf(marks[0]);if(f.some(x=>!extent[k].has(x)))throw Error("lost face read");}checks++;}
}
console.log(checks+" exact periodic cutoff face assignments");
