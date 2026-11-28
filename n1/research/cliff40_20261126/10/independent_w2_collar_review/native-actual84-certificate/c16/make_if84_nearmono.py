from pathlib import Path
s=Path('native48_orbit_shell_sixth_near_interface83.cpp').read_text()
s=s.replace('for(int ell=0;ell<=2;ell++){','for(int ell=0;ell<=0;ell++){')
s=s.replace('a=local.a/F7.a;cut={a,(local.b-a*F7.b)/F7.a};','K FF=prod(F7,F7);a=local.a/FF.a;cut={a,(local.b-a*FF.b)/FF.a};')
a=s.index('  int d=24-ell;');s=s[:a]+r'''
  for(int j=0;j<n;j++){
   auto x=ym(contact[j],w[j]);
   cout<<j;for(auto q:{x.z,x.ss})cout<<","<<q.a.a<<","<<q.a.b<<","<<q.b.a<<","<<q.b.b;cout<<endl;
  }
 }
 cerr<<"near raw center "<<offset<<"; removed two native x F7"<<endl;
}
'''
Path('native48_orbit_shell_sixth_interface84_nearmono.cpp').write_text(s)
