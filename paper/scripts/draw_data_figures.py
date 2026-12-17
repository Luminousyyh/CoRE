#!/usr/bin/env python3
"""Stable public entry point for all eight frozen-input DATA figures."""
import runpy
from pathlib import Path
runpy.run_path(str(Path(__file__).resolve().parents[1]/'figure_sources/draw_data_figures.py'),run_name='__main__')
